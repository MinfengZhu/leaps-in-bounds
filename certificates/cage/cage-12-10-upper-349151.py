"""A 12-regular graph of girth 10 on 349151 vertices.
Start with calderaprime's cage-12-11-upper-354161 and excise 5010
further vertices. CUTS encodes each vertex and a matching of its
current neighbors in mixed radix, with bases 11, 9, ..., 1.
"""
import base64
import lzma
import struct
import sys
import numpy as np

Q = 11
# GF(Q) = GF(P)[t]/(reduction): t^DEG = the element LOW, elements are integers written in base P
P, DEG, LOW = (11, 1, 0)

# the deleted lines (vertex numbers) and the new edges (pairs of points)
REMOVED = [177203, 177239, 178638, 180092, 182967, 184486, 185920, 188899, 190334, 191714, 191750, 193049, 193119, 193130, 194397, 194413, 194434, 194439, 195777, 197028, 197071, 197106, 199710, 199757, 201036, 201122, 202412, 203702, 205047, 206415, 207691, 209018, 209028, 210386, 210420, 211699, 211728, 213013, 214381, 214439, 215730, 217045, 217063, 221068, 223736, 225054, 227657, 227720, 230314, 230370, 231646, 232986, 234350, 234412, 237009, 237091, 239676, 239705, 241069, 241079, 243662, 243704, 243735, 244979, 245058, 246320, 246399, 247632, 247688, 250326, 251658, 251676, 253029, 254343, 254395, 256987, 256997, 258381, 259711, 261026, 261035, 263653, 265016, 265052, 270289, 270308, 271683, 273040, 274312, 275713, 278316, 279669, 280955, 282275, 282329, 283611, 286342, 286356, 290247, 290293, 291609, 291627, 291665, 296933, 296966, 297022, 299618, 299683, 302318, 302335, 304910, 306320, 306335, 307570, 307578, 307664, 308951, 310324, 310350, 311653, 311665, 312928, 313014, 314233, 315665, 316915, 316968, 318274, 319619, 319671, 320896, 320997, 322223, 322283, 323604, 324956, 327561, 327607, 328893, 328962, 328993, 330211, 330249, 330305, 331564, 331631, 332874, 334295, 335553, 335576, 336976]
NEW = [(3, 41893), (6, 108132), (123, 50014), (244, 152338), (484, 124362), (610, 74835), (730, 56543), (978, 92277), (1098, 32215), (1213, 80409), (1216, 54856), (1333, 152087), (1340, 129806), (1341, 89974), (1456, 98447), (1457, 141186), (1459, 119879), (1460, 34145), (1581, 84635), (1695, 156329), (1699, 118067), (1702, 24696), (1939, 139856), (1943, 85606), (2059, 88517), (2067, 118910), (2185, 149555), (2302, 73748), (2424, 100747), (2548, 121577), (2663, 85971), (2784, 74107), (2785, 40926), (2908, 117585), (2912, 151723), (3028, 130649), (3030, 150151), (3147, 126057), (3272, 120976), (3277, 73008), (3394, 87667), (3514, 76407), (3515, 39347), (3879, 132117), (4121, 19259), (4241, 116363), (4478, 155118), (4483, 26389), (4719, 105957), (4724, 159839), (4840, 75445), (4962, 22164), (5086, 110921), (5092, 54732), (5327, 92398), (5334, 42857), (5569, 106922), (5572, 87185), (5696, 113942), (5697, 80891), (5932, 81367), (5935, 33788), (5938, 88639), (6051, 25913), (6058, 78465), (6173, 166031), (6180, 27726), (6292, 67565), (6298, 39470), (6537, 26270), (6657, 65632), (6659, 120000), (6782, 87059), (6902, 137323), (6906, 66478), (7142, 102190), (7143, 31485), (7269, 83067), (7390, 99414), (7509, 104145), (7510, 154990), (7748, 33420), (7872, 17444), (7875, 75689), (8350, 55937), (8352, 32934), (8477, 20945), (8600, 38389), (8716, 95053), (8843, 117708), (9080, 44563), (9203, 103898), (9319, 128600), (9439, 95295), (9444, 18048), (9560, 139013), (9809, 99896), (9810, 43590), (10164, 35480), (10168, 48681), (10287, 63937), (10289, 158626), (10292, 133199), (10770, 108497), (10773, 54614), (10778, 28325), (11014, 48558), (11020, 155963), (11260, 147973), (11261, 120726), (11496, 154147), (11624, 151128), (11625, 46984), (11737, 43712), (11738, 23606), (11746, 53763), (11863, 145184), (11987, 17686), (11989, 69743), (12108, 156932), (12109, 136834), (12223, 126174), (12231, 159958), (12342, 148221), (12472, 26029), (12586, 151367), (12591, 128348), (12709, 28204), (12832, 26755), (12836, 45173), (12948, 68413), (12957, 150030), (13068, 158258), (13074, 143733), (13194, 104259), (13316, 98198), (13553, 28087), (13557, 49041), (13674, 42744), (13680, 99174), (13683, 20463), (13794, 157658), (13797, 141069), (13802, 45530), (13917, 122546), (13923, 35968), (14036, 96633), (14165, 126297), (14279, 57877), (14281, 133569), (14409, 140702), (14656, 135741), (14898, 48070), (14903, 91669), (15021, 144575), (15146, 139253), (15257, 140703), (15387, 135626), (15501, 125932), (15507, 55453), (15625, 129205), (15628, 37653), (15865, 33305), (15868, 78952), (15991, 48439), (16104, 119522), (16346, 35235), (16354, 164698), (16472, 140339), (16834, 92632), (16836, 161069), (17314, 161673), (17320, 144090), (17558, 90463), (17566, 162515), (17678, 79673), (17801, 92995), (17803, 163603), (17808, 49168), (18047, 119274), (18285, 54971), (18286, 131615), (18405, 166755), (18412, 134780), (18648, 128354), (18652, 163244), (18654, 57637), (18887, 79558), (19135, 41047), (19251, 90697), (19252, 58611), (19374, 51829), (19495, 62362), (19501, 99778), (19502, 102694), (19737, 171348), (19860, 141309), (19861, 167967), (19983, 44565), (19984, 87542), (19986, 99175), (20105, 128116), (20218, 119399), (20227, 38501), (20347, 143606), (20464, 83303), (20584, 47587), (20588, 126052), (20707, 109348), (20832, 67932), (20950, 121460), (20952, 75811), (21066, 69983), (21067, 139497), (21069, 93484), (21187, 44690), (21191, 77496), (21437, 87921), (21793, 132481), (21915, 59092), (22399, 110196), (22404, 140583), (22405, 166995), (22518, 86096), (22641, 93964), (22642, 70714), (22759, 116727), (22767, 33057), (22885, 135139), (23005, 137558), (23246, 127751), (23371, 64664), (23372, 89008), (23485, 117464), (23489, 51947), (23490, 163120), (23735, 123150), (23858, 65388), (23974, 143249), (23979, 85733), (24090, 46983), (24091, 140461), (24216, 74359), (24584, 148945), (24818, 82214), (24820, 125085), (24824, 95418), (25060, 94093), (25302, 94934), (25425, 41290), (25665, 131872), (25669, 170142), (25785, 108501), (25914, 170744), (26274, 84274), (26275, 163732), (26511, 55695), (26631, 102198), (26634, 60916), (26999, 42255), (27236, 95660), (27237, 40204), (27238, 139739), (27241, 170984), (27357, 116489), (27485, 37541), (27723, 141669), (27730, 45053), (27847, 96510), (27967, 163364), (27969, 82462), (28086, 49288), (28088, 32574), (28209, 57268), (28332, 38144), (28455, 126657), (28574, 69024), (28819, 86935), (28933, 163972), (28934, 54852), (28937, 77380), (28939, 106202), (29058, 172439), (29061, 142276), (29427, 106928), (29434, 50613), (29553, 129559), (29554, 54002), (29797, 135988), (29914, 104026), (29916, 173045), (30032, 149305), (30034, 146270), (30156, 166273), (30159, 49526), (30397, 125694), (30400, 157057), (30401, 61878), (30402, 46384), (30514, 54608), (30520, 115034), (30644, 65999), (30878, 104748), (31123, 147372), (31242, 154395), (31603, 120001), (31605, 59825), (31853, 118797), (31970, 108979), (32088, 174859), (32093, 157170), (32097, 124728), (32216, 169417), (32334, 158386), (32452, 46502), (32698, 62124), (32814, 49167), (32819, 100375), (32944, 161675), (33060, 154510), (33062, 106566), (33297, 46143), (33300, 160436), (33421, 68897), (33539, 63942), (33540, 138289), (33541, 47233), (33668, 44320), (33781, 66233), (33791, 51099), (33908, 52429), (33911, 169539), (34386, 151486), (34388, 115153), (34394, 58113), (34508, 105599), (34517, 128594), (34749, 161311), (34754, 121455), (35000, 174493), (35122, 69749), (35485, 159715), (35596, 66844), (35717, 68655), (35964, 69382), (36081, 99775), (36211, 164580), (36688, 115274), (36810, 139007), (36934, 136833), (37176, 107649), (37540, 62481), (38026, 154150), (38137, 144219), (38141, 48559), (38261, 171955), (38386, 120730), (38510, 171232), (38631, 162879), (38744, 94092), (38752, 165055), (38988, 46015), (38990, 71321), (39106, 89001), (39110, 52555), (39113, 103297), (39236, 60912), (39353, 173652), (39355, 148943), (39597, 160076), (39713, 172800), (39834, 118186), (39962, 148702), (40082, 121935), (40194, 50737), (40199, 114913), (40444, 128115), (40686, 145058), (41051, 170506), (41169, 104139), (41172, 95536), (41527, 70231), (41646, 125935), (41655, 160807), (41769, 67209), (41895, 153423), (42009, 158750), (42012, 101957), (42252, 97714), (42254, 53279), (42493, 167477), (42497, 104504), (42500, 92633), (42621, 160202), (42622, 129923), (42738, 50491), (42984, 84885), (43099, 56912), (43101, 94933), (43348, 130533), (43465, 61639), (43467, 45055), (43470, 88648), (43588, 127387), (43707, 62610), (43713, 107532), (44200, 144334), (44321, 147736), (44561, 95297), (44564, 83551), (44929, 159469), (45052, 163484), (45172, 135140), (45416, 76527), (45652, 75200), (45895, 93722), (46017, 127630), (46018, 146272), (46023, 164942), (46134, 141918), (46379, 68415), (46385, 133690), (46386, 174497), (46498, 137442), (46623, 84398), (46625, 71078), (46740, 135018), (46743, 107044), (46867, 153063), (46987, 68899), (46988, 119881), (47103, 165905), (47229, 152936), (47351, 73266), (47353, 97598), (47955, 131020), (48193, 92276), (48316, 137078), (48435, 90334), (48442, 76285), (48555, 102318), (48563, 129688), (48564, 131992), (48675, 98319), (48797, 168806), (48800, 100143), (48806, 124241), (48917, 58973), (48924, 149188), (49045, 119037), (49285, 125081), (49403, 142396), (49771, 123517), (50007, 146032), (50129, 120734), (50252, 117588), (50495, 140944), (50733, 126300), (50739, 68173), (50974, 95908), (51220, 132963), (51221, 153418), (51225, 93245), (51580, 78594), (51701, 69508), (51826, 92516), (51943, 76773), (52066, 171226), (52430, 141670), (52552, 137676), (52672, 162880), (53038, 86086), (53154, 67447), (53162, 125937), (53277, 84150), (54124, 73013), (54251, 88036), (54491, 136831), (54734, 93115), (54846, 90213), (54847, 80883), (55097, 174857), (55210, 120846), (55333, 124355), (55340, 77981), (55578, 147008), (55581, 162764), (55814, 125451), (55943, 100385), (56061, 133927), (56180, 71436), (56183, 80770), (56427, 74717), (56546, 93478), (56661, 130535), (56668, 65627), (56904, 164460), (57147, 59699), (57148, 102077), (57276, 80281), (57518, 122066), (57995, 134173), (58123, 61759), (58355, 88762), (58615, 113701), (58850, 116849), (58977, 172679), (58980, 105354), (59096, 76287), (59214, 98326), (59221, 85730), (59340, 156567), (59344, 137072), (59580, 170022), (59942, 162518), (60070, 97715), (60185, 82102), (60303, 155362), (60423, 141917), (60426, 147731), (60549, 143485), (60550, 150637), (60791, 107049), (60795, 85006), (60796, 146031), (60914, 174622), (61035, 140945), (61279, 93481), (61280, 172804), (61393, 154023), (61398, 137202), (61401, 78227), (61641, 139254), (61643, 103300), (61762, 83308), (61885, 161671), (62118, 159106), (62126, 116125), (62247, 146772), (62363, 105837), (62366, 162274), (62482, 115879), (62488, 170748), (62723, 83063), (62974, 93851), (63087, 86092), (63095, 141799), (63331, 77139), (63332, 95780), (63455, 113578), (64055, 170388), (64417, 103532), (64663, 144452), (64782, 108495), (65029, 151487), (65151, 125444), (65391, 78948), (65505, 148217), (65510, 145908), (65513, 100743), (65635, 173286), (65750, 144944), (65989, 174375), (66232, 150398), (66358, 82585), (66836, 139983), (66838, 85241), (66841, 163968), (66842, 91062), (67202, 171350), (67683, 167968), (67808, 154871), (67814, 135257), (68292, 160316), (68418, 163604), (68776, 103777), (68902, 113821), (69135, 143973), (69383, 174743), (69624, 171591), (69746, 97835), (70104, 98446), (70107, 76898), (70113, 115391), (70224, 166998), (70355, 153906), (70466, 79073), (70469, 104267), (70588, 94698), (70718, 157051), (70832, 101835), (70836, 76046), (70837, 146273), (70950, 166152), (71081, 98563), (71197, 85128), (71198, 91910), (71440, 108977), (71681, 82829), (71798, 168810), (71801, 145787), (71807, 90214), (72288, 173776), (72402, 156084), (72406, 101464), (72407, 115270), (72653, 134298), (73009, 87543), (73264, 128959), (73270, 175108), (73390, 122426), (73502, 131136), (73994, 152337), (74473, 91907), (74592, 104141), (74597, 151369), (74839, 152455), (74841, 130410), (74956, 96140), (74961, 119759), (75560, 98207), (75564, 154878), (75804, 160679), (75925, 120729), (75926, 104630), (75930, 154386), (75932, 145910), (76166, 105592), (76171, 124847), (76291, 119519), (76528, 131990), (76769, 140225), (77017, 162275), (77134, 111407), (77622, 109102), (77980, 128358), (78347, 165303), (78348, 126294), (79434, 118430), (79436, 112854), (79683, 128590), (80036, 159475), (80042, 114906), (80043, 94449), (80287, 126906), (80403, 146525), (80524, 91305), (80769, 166269), (80887, 162524), (80890, 156570), (81132, 113580), (81253, 170872), (81489, 166025), (81609, 134655), (81736, 161189), (81858, 162637), (81979, 173772), (81982, 119884), (82101, 175220), (82338, 99408), (82457, 173892), (82458, 115036), (82944, 107893), (83185, 123271), (83305, 143250), (83548, 168207), (83671, 103054), (83794, 120977), (84036, 131262), (84517, 165056), (84520, 121574), (84523, 133562), (85001, 152573), (85004, 144823), (85127, 172202), (85361, 158990), (85362, 89611), (85367, 104872), (85603, 170505), (85607, 158136), (85726, 123031), (85731, 107407), (85968, 137800), (85975, 105468), (86453, 119402), (86456, 103535), (86573, 112002), (86819, 139740), (86821, 104500), (86937, 129679), (87057, 107043), (87178, 135740), (87669, 162155), (88159, 154995), (88400, 163734), (88401, 158022), (88404, 105712), (88643, 126177), (88644, 143855), (88769, 153297), (89011, 152331), (89371, 170742), (89372, 148459), (89494, 117347), (89732, 112123), (89735, 158989), (90336, 116002), (90939, 116243), (91184, 124356), (91307, 105347), (91429, 163485), (91550, 149063), (91789, 165427), (92389, 108618), (92638, 158137), (92879, 106324), (92999, 124963), (93359, 175228), (93362, 111883), (93366, 157662), (93479, 117821), (94330, 110312), (94448, 106203), (94455, 146763), (94819, 165178), (95057, 172317), (95058, 116726), (95060, 122298), (95178, 128958), (95419, 118670), (95659, 115037), (95665, 156449), (95778, 128228), (95898, 153902), (96019, 119395), (96392, 117583), (96625, 125088), (96627, 108131), (96751, 168201), (96755, 105231), (96987, 109469), (97354, 147617), (97474, 152572), (97593, 153659), (97601, 107048), (98206, 129560), (98327, 108859), (99166, 169656), (99412, 148587), (99528, 171231), (99655, 165908), (99894, 123394), (100012, 154750), (100021, 109105), (100617, 161556), (100742, 126058), (100862, 107411), (101586, 115278), (101593, 154148), (102078, 127746), (102193, 131252), (102199, 103895), (102691, 124603), (102815, 170500), (102937, 139621), (103049, 163847), (103057, 138287), (103172, 142033), (103291, 121579), (103775, 167721), (103899, 131999), (104742, 146766), (104989, 160193), (105106, 131141), (105349, 139128), (105834, 123268), (106073, 174498), (106074, 151363), (106080, 137801), (106320, 133813), (106321, 156815), (106436, 173409), (106561, 129928), (107050, 157904), (107283, 123148), (107410, 147737), (107413, 146153), (107414, 161427), (107646, 120613), (107653, 153426), (107774, 166629), (108019, 148216), (108498, 117468), (108737, 166023), (108981, 156927), (109225, 133685), (109228, 163126), (109345, 140348), (109466, 174140), (109582, 141795), (109591, 169534), (109953, 168206), (110439, 167846), (110680, 164822), (110917, 130044), (111401, 159830), (111525, 154872), (112004, 160687), (113212, 147615), (113697, 117945), (113824, 123636), (113945, 143605), (114423, 157539), (114553, 129809), (114914, 154753), (115033, 156081), (115639, 161554), (115762, 167482), (115883, 138887), (116004, 145066), (116119, 169294), (116600, 162154), (116610, 132846), (116728, 160322), (117344, 138890), (118184, 140098), (118313, 150153), (118913, 146033), (118918, 164701), (119641, 131878), (120607, 138165), (120609, 152217), (121210, 136348), (121334, 133202), (122059, 148582), (122300, 142162), (123878, 168815), (124361, 156089), (124483, 132836), (124598, 147250), (124607, 162031), (125207, 148456), (125211, 131991), (125445, 153176), (126054, 141549), (126778, 163730), (127026, 136596), (127140, 145543), (127380, 165179), (127508, 171711), (127509, 153301), (127743, 148098), (127871, 145065), (128111, 133810), (128835, 146765), (128838, 168934), (129562, 144816), (130528, 137804), (131134, 145668), (131993, 168202), (132842, 154628), (133201, 158144), (134049, 155968), (134296, 161063), (134659, 158865), (135256, 149311), (135262, 168453), (136105, 152695), (137197, 152208), (137440, 169176), (137563, 171470), (137680, 149070), (137926, 164935), (138402, 174016), (138894, 158751), (140217, 154146), (140707, 160680), (140832, 159598), (140943, 165783), (141073, 175224), (141921, 170746), (142034, 151732), (142639, 154754), (142768, 153296), (142886, 159835), (143243, 173889), (143251, 156814), (143976, 165182), (145542, 173774), (145907, 169057), (146276, 166633), (147858, 169782), (148708, 170510), (149306, 171957), (153667, 163486), (154024, 168325), (154143, 173051), (154869, 168687), (155242, 164575), (155605, 169048), (157050, 165788), (157537, 173656), (157775, 161790), (157896, 162401), (160556, 173171), (160922, 162160)]
# generators of a group of automorphisms: 7x7 matrices acting on the coordinates (may be empty)
AUTOMORPHISMS = []


def field():
    dig = [[(x // P**i) % P for i in range(DEG)] for x in range(Q)]
    enc = lambda cs: sum((c % P) * P**i for i, c in enumerate(cs))

    def mult(a, b):
        co = [0] * (2 * DEG - 1)
        for i, x in enumerate(dig[a]):
            for j, y in enumerate(dig[b]):
                co[i + j] += x * y
        for i in range(len(co) - 1, DEG - 1, -1):
            for j, c in enumerate(dig[LOW]):
                co[i - DEG + j] -= co[i] * c
        return enc(co[:DEG])

    add = np.array([[enc([u + v for u, v in zip(x, y)]) for y in dig] for x in dig], dtype=np.uint8)
    mul = np.array([[mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
    neg = np.array([int(np.nonzero(add[x] == 0)[0][0]) for x in range(Q)], dtype=np.uint8)
    inv = np.array([0] + [int(np.nonzero(mul[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)
    return add, mul, neg, inv


ADD, MUL, NEG, INV = field()


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def on_quadric(V):
    a, b, c, d, e, f, g = V.T
    return ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]] == 0


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            block = block[on_quadric(block)]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(points):
    """the Q+1 other-point directions of the lines on each of the given points"""
    n = len(points)
    a, b, c, d, e, f, g = points.T
    A, B, C, D, E, F, G = NEG[points].T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(points == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [B, a, z, z, z, g, F], [C, z, a, z, G, z, e], [D, z, z, a, f, E, z],
            [e, z, D, c, A, z, z], [f, d, z, B, z, A, z], [g, C, b, z, z, z, A], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = NEG[R[w, :, j]]
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = NEG[R[w, pivot[w, j], fr[w]]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    """points 0..m-1 (in lexicographic order by leading position), lines m..2m-1 (sorted by their points)"""

    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            points = self.pts[lo:lo + 20000]
            d = directions(points)
            pv = np.argmax(points != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(points, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = points[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        self.lines = L[order]
        del L, lk, order

    def neighbours(self):
        m = self.m
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = self.lines
        flat = self.lines.ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
        return N

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def permutation(self, matrix):
        """the collineation given by a 7x7 matrix, on points and lines"""
        m = self.m
        img = np.empty(m, dtype=np.int32)
        M = np.array(matrix, dtype=np.uint8).reshape(7, 7)
        for lo in range(0, m, 100000):
            points = self.pts[lo:lo + 100000]
            V = np.zeros_like(points)
            for i in range(7):
                for j in range(7):
                    if M[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[M[i, j], points[:, j]]]
            assert np.all(on_quadric(V))
            img[lo:lo + 100000] = self.index(normalize(V))
        out = np.empty(2 * m, dtype=np.int32)
        out[:m] = img
        for lo in range(0, m, 100000):
            W = np.sort(img[self.lines[lo:lo + 100000]], axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.lines[i], W)
            out[m + lo:m + lo + 100000] = m + i
        return out


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        items[at + size - 1] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")


CUTS = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;GB<Bu3Z2WiF||V2~f5hmgzXH>9>2PD$wrV%VRcq0yL}KS&OGU$W?imGjzJ3@I<Z>1dFc^X;*C?a;Q>d"
    "fC@756{Ra-dTu5Uww0DWcO&Xn1!pL)(&Y{eh_`ES&EniclE9gbuILErJ52R5ls}pNpZR6dX_P??G8HvBXXWQ2_=6j{W&uPzT31im3qx+_2<oc;"
    "e;H0?))hR=rAW<MpNsG3i>>h|77qxMdKw>WBM?MbM~=zvJN6>$nS%;bl`HL@kuss}H&v@{(FD-)o`{QY2fowWaDQ(aMtyqy8m9wSbq$ru%Tl_?"
    "x{slyeV^zuCVQlLZ8L=EcH)9lAvCq49(^lRJJd?2Ok68xeGQGW22UITN&U1M`u;al<uK{rcjf$WB1*wZF-i^ED)JRHh}OSsa9pSnQ25tP6C=S$"
    "IXk6MkX}4`vbWyz0t7}ax7b+OM;b+{Epcj(9o1J#1SGWoGndyjJxk({zrt!#_g7va<(%sA%`q6nwQDW<o)|(|iuvv*Y!l6amcROhbGSGw#<sRM"
    "^6UUUyy~TJLf;98P&rA*2$D(ap~ra0PQ*?uE7A@)d#=&p)@&4sx8S^(MKD0^`=sq?sHR)bz*-dwxeNr(yCOM#NF|LHq93a$NI5K)I<+}F^0Uu?"
    "EWadfk>uzq$Po(VGJ&d(NGTbj4KPTA*^i+&u?PcqIhJh=g`tcL9iSrTW~cWo_u6_Cd^i27>j;b7C{4w(C?2*8kvS^tAF&Sh-r7OVeJAql4Cf;@"
    "tJb`GqdeiIOB;~bs<X#F$DMq$IhQZ0ApcBqf+V^djj_=XktTvL(==*B;a5M7WnD<98kxmVS&h10o46YH&ug}3bfu;tJ_&1d2$0JjB6=3}Z8NXw"
    "H~37=uY&wZJJn6uWS2R+Gb0SJ;|k#Hy9e%hYd^FPX_EBIC0gvnwVtCsO}4?zw_ABo0FkfivK=QTjd(S|_CH(>&ugbfDqP5&Nm?3j?&kLmJ&Feu"
    "xt5^nqzb_hxr{hSSXV6rOE4Vkvbgv?F(G+RLM9gIoPLe04am-9#o*-~v7jD!g3W`*?zu$AOkN1x+dFLvmG^~bh?XVRQ`ojGp%41@I~@ffYwhtt"
    "vrmAugG`%_Q3@8OAuP0fE)!TNo;wE5KL)5nC3b99VX480o=+p~1@5kPnntzDIYay4lGg|4u#c@hVwQB-*A5r;p=xR={e?=T!m4&M(q(6o6`0ei"
    "kM13ccu-ba%@T=9gj;^}9$%Kl+RBDMn820BZpE`{SM}J%Ke$#>M^+SVE9>mILb+Ssl6<Gn^gWxr84pi$kkm{}DCpMmzFnaa-vNgu=QS-kJ*!H{"
    "3qF;_vOa0?M!;0kVJ~4P?e7mB+jc4S#W-@L6MCXZNv2&e@L|r6JA1^qZF7?ATqfAmj4OUI7*$9TP|*t-<SOgxq5VswUkVx`RvI;GxTJtH?aKff"
    "=5bk+ei}h}?W9dTj=?2OW7DngLN4jCkNT%=bNrg)IlGGJk8>}LfPtgVozLdF0S~one02kAZ})+Ya_21~cn@GNShkCYtIT=#jFo&f0b&aBhFa{j"
    "(!AK*XM=5ZvdMCiu?@BS(aSPj=tvBH5kx3=|NY>>!ZC`+!)FFZTh&Xbv3EPE?U3Gc@Pl}F869)5iN^MUcR5J97m$Yc888kcFza16C%JAPqHlz7"
    "+!xm=%u^0O7L*O8ElX?rzTbd<Yn!d3a%8xk&a4g5fHh{So}^26zI#<RfU2Nz-%Eka@Y!@G@zmNCX{kwz8ksbxs%)3MB!m-Qf|AVq*VbQeewdU9"
    "uSp!n6aHx|1AyNQ+NP5v82Vb-F&+EZ=mmgUQ6o$|-OnvRij!oF<snt!!irK`Zsm2OOmTH|<9C>g`oz|5KX4`<x)8>?v&mL?Q$p{b2amVoLvU}Z"
    "qN$)}TSKbWCz1ppME_O>+uHdp>#Jh?`s|T;&}V+n>fJTOL!;Xa>?3vmomT>fc6!xAU4Uz<!7S0FI1^4Mbo@7u3=<Nkr1kR}r@-eNY%`*u9^-La"
    "4_O7hSAW-=G>j6B#6=X^DZ-Y)J?#l7Xr&PWpxoz9I4gBY>L)cyxv2}otph2RA#fc+h;)*;f+adzS|iZ5XB@v1eE#*npa$-WKHUihYGA6G4ek@k"
    "RLSAkaQtioV^A1`XxXU)c6AP~KR?{a9xoz`hW(bqjv+Lc8F{F|Qi(4*IBggVp>E_C47G0*7z~!g&EY9*WKslc57A@Q`10WZ8Xp`4V$xH>y>+Qi"
    "kg18P*Eq=U-u}#y&$M49oGCF49lQRc^g2|66w}764zKX<cH~)j1}_GHM7d>zh0Z!*MzjWXI4P&EPU5+@59>6}AV+R0z8&6Ar73-d)U(SDPMKs8"
    "ro|XZ&MwzXZugJS66_Li$1;>dEWK9#dCzmfUe?P(jV+VM6r_nPQeJ0;t~1O0MUoV}@EvAqfgnGzVj($t6z%4&2Xc<VE7@}^Mzj7;FOr#yqO+X2"
    "DQQwVoPQr2WHhi4QUOQ^t=I}&X{T9B^y^8Jwg|E>P9buqN8~`gLJrLukwUz%F@k?iU3m3Fq;d!DP`Jy4Y-Y5fa%yiyMKG$f2Cp=}XWT7p#ySfL"
    "sAZYMh7g2=Cm@UP(dI>mCZ1*RNt+``PD#JH&VKZz_s&oXlw~=>b?0tE64)nvj1XK#06rOF*K>`Kd4^-;g?rn5bbb!lZ_mz8v{bCsrSoyfReYG>"
    "j}n$kLOn$v4J@=^G0w^dM#td;iPkLtDQ23|$`K5oQL7R5o6>yIZ6i%NIC=FNOnv}8Z=8(+G;1A>7D`TnSAnupdko`XPcun1%Z-AN>FMBUVn%a%"
    "blo~MdTs=e`U|$<zDI~QT`am0SY^%B+|=CaEQ<>J6G=)<@KuOX!a(!CTD#MttHmg@)qV!L3-CpG{)hugC!ceD@|8uTzJ$9UXs_5GG2Q0&YD=5D"
    "8(Vm9gjWbcTIo<I3F2cSG;;R+m9sw6htPURxXBh>XhotIAhDH*Notg^w)r9P%em#aYzwNsLfUZX&KZ3F_z1Ja>Qylzooh5)ub`6W)r!h2f@r8>"
    "yK)A5*&%m`%Nr*RK5Uh*<lF>;hEAv||2UbMS4PS2U0p`#N&#k>Y(U^7^WHl>LK?av8TD<k+KWYvpV@AO1T5T}W0;nictX(G1E78lQMoyaZ<~Pe"
    "c18vdc6xkWU37T(1Z1dp5kdjZroKm?nhdZ3?I$FwU@U8j?{WvL6qf{_XAAe^?!lb{>kC-Dd}OGgC{a^|WhrVZZnTF2_o$EgQIlizm0$v@@IGRO"
    "7wN;7sK-)OSsk9~@oYKOy}~-rfGw_@4`JInhHAZj#R%dJePu23gjIAW)cQ4_V`FB4uUDl(19;Zf-^9?I|F*j>s5~=q4LxG`yttBj3-)yyx8D5k"
    "?qR7d-ypSEsJK~}$TXD~_*AcWUfrCzeWo$Swl^qy<zTrV$|Cltct|?-F&Th!@uhVic|+9PfN1OCCBE2uGb|3CR(bLA{<5}Ti^^pnVL}Vxmm(8;"
    ")25Csy$;#8m|e|yiXkTZV4<m_LjBCN2<El?K3F=i>g7J{5p7#65RNUHBjWW{D-&_U3>|8f7#R6-ugispS#Fpyy$B_N)xuTxGZ3y`+sGj^0^x)G"
    "22)NQl3s-p8<{UDbshoYaQHW2HgVZC$cq=7k`NV|!Xh%C^ecT1DxsK3^y)h*;tD+NIsVRoI6>daROL8n<MTs$*!3@^S|_gMQ6uZYr0B4n!df<t"
    "QVPL1L5*57$blXJN>V(eSiTngo_vdZQtd0GOc|=JketOGihnRx?X6MI3A_Z%9A9X-MTLG*Ec+Fqnoud72%)-hZ3#B2!(Z1x6iu=VBH9v|)u&g_"
    "K7;fYNDMba?(H!dD;4g4!q%|}md`|X?5@7HhC6Pr#Ov}}?ICW@PCfCR25cU5&~<@Mpqh?Z0{7nXW0iU$4gChqeBkD#C=is5hQI*8l6eUYG}rmJ"
    "7jkq9z)&i&oBjmn@WCN##Ol7ej7od~>!dOeTn)3Qqz0t6xw1U;pRMcGa_>3koL`TwwQ7|I3dL@KWlA1v_`1@*sei0o-k`Fb#xM3!WxOpX`(JCl"
    "yDpa(piA8I26yu&vy~BDdT9l)$izc1x+6@a(F-wKm2MqMY141lA)?HMT1Z!Bi`QnlqN;16f#yXRAfZWQ@IFK-8vr2X4IB$1g+Fc0QAdQHkI@#B"
    "D&L)&V%a{p96iyja?6a_jr1<3(2;~W58ExPqaqDe)*%%rs-8i4`9H3rwjmk;uUjvC4oXUX=!(tI57w)NnMNx>(tpl#;!Sq={i)T$GcBUn?vOjw"
    "afBMXd}@T9i80;%phBX-1SuoKp13zGNwYZ}v%2mfd*TW7NpCr1)o^BSFP)j-A(WYZ_O8J&w|%OWzs`)Cgu6chcGe2zyU4ZH{QLF1m>npNru>Yb"
    "3FlFa0AutX&*8j{U8hBJ{{IoOt?D+XBB}VmQNA@H1Ot&n!fB$nJq@7QN&HzH(-V%f&P`Mw(jC+VO|uhFb)7Ew3lSCS{n+RXTPmQCM>*;}SA`}d"
    "2R4D*$(8ud@{yBK$){XH<0g<Dh5HOA{X@xgppN23TIrFW2MXSf*$XU}2zE+)w)bT1KS@N001(glh+%$}Iy7Qyq6*_hW~qI3JC~m23MY9AGj`Jd"
    "s08&zy^If%0TN(3af}(s!SZHpo3+RF)iuOkoq+i0#Vd8Jt#(6@HFpOolI*+$rckb>$kNx}6SHSOb_6a1LUt0yx^+tSAl%cg`QUAMk?Kq2>p>cu"
    "m`W_rUJxjk@Of(*Qv%s5U=fQ(MR?iKq<-=Lb5%SmO*;K+dA(<my$KGC1X~eDPMmN*!go%hx*iM(uXlOEfGU7<rSzNx2%q*{_u*s;mg&<xJYMd?"
    "ZGBFx`I6MMqZoRPU;p3I4h*Oem3rX99($R|gQ$=#n}6cs6QeN^*3UvtbGVw0v3A7-OYH9Qw!JAD6vgvEB-X<=VH(@GFuD@f0TYLLB%X@fv(X>!"
    "EbCx;+X7C9`!)|mqIz$zis5V&XI6#_R%ItIA`0pzvA?NI(&uF#aX@7UjJQ*nObp{9k2&rExrBd}q2`+pP+!Yq;sWB&|Mb;DXp=SY{HcA2MeL&7"
    "P}`Z$55jy6-I_7b#2)>4;GB+vkg+^q26n41F%Z5TOv;?}syb_B$){4v5%$y&a{$ikUAbGlrK5Ub{Z`@^LNJHW5?ob)XL{U?0uP{4>7f$j^j<h9"
    "OujoE@LdcNk2EK)Fv4H_1VDVR(NyTrF#;uL4xH}Lbniwsm4UV+-^9=|pCf`3s+?)$*G=Me<>HQUO@MEIUaiuX=0*i+f@O_2YRNiPij50R?F<or"
    ";Te}Z`EMWHU>2=8x7lLRxd`2-zj_s1cXt}ekC06tXWsD~N+r1Dq_Z`TD6joQeD!!(oO3N2cPdUVt~<3!CGTwTIa4FPBehxoWlxXXUGRS|;T)6q"
    "c5*)Bu~Ea_(mv`Z^H$=o+avp?4CL39OSBYJQS!uv96HN+vPcc_d**LVk40z(EjP@rr&R=^P1A5;NedS^Qzi6Z_CAN13so~1VG48ppyfWCQNM!2"
    "6zS{D_oB@0)Ea6rzJ}Qbu%R#Nc(&*dwf3Ni`ogRboM*;~9pkh(32Ba&UVHTfvdCuo3Au&Iv7kr3ib&m-UyoPfG>889XsJ=phRfP%Z#iGaY&itd"
    "g|gRmDp^@Cj_Be+h8z%c#>g^pzyqR1rBq~-O{mb5x7R+3m)03p8Q{KnKSQHW2H>`s)N3D$zx9rDBIX^J&kfLcoeoE}wt%sBjM(m9qZ2RrP<h*r"
    "%z8T92_wEY5uzG@JRD&a#E3tP`bxhT4WJ)Mc7@hnn{g4`bV~IubzDc7(CAa}@rPT)Gh}}Ya%zPtzd(;j3d=h5mN}tOHab&SQw+T(5^5r_p_`nU"
    "CqzG`pfl95;0L2UUKrW>yhB!19Ml^=2O%u0N$VP|QN9V3@*`)Uhql+EFZsm$REP$<{pP`<@F8WGUfbORAHMBQP?Ulst8KE+Rmzr&W5Dv|DnukK"
    "S%z=05$*Z1K|JHHx}eFZBvC=k`6w0?lAGo`4S|xQHONf-^9Zh(-_lsB*9;m}UZYZL_UmLld$T7F#Q37~1ZPIrW=O3pPxs;%<seo1I*QD9?bWQy"
    "7ZsSty=b~i;YI%KVTIaMBAKC(W%6Dpxk%Sb2QtyoW`p$P_-TbT$L(*iBX@jRCiKvL7p+xk$A@)_rge;?NC7BwwbUbT*$=U`SDPzu)sWs>8b~+N"
    "BqfA99Sm+7UOG-gz2c<tP@`J)4Y!PaH$9d0;XGb$9g51=cVW*Sp!cxa=tgeu>%lojF=y#E1qlBZGT>LyOxvG9AmiU=Ck$#vK<@F!t^TIJ-o`s#"
    "(U*SH4e(P02{R`ZMFWOsiy$v`U+JP!s+GQzX)vGYRXtacG=LBBs>;Zgn&LYd^pP2&G`O-9@LC`s4y-RTjyEl9c&eygW5oC1K9|C7k*-W}>F=eY"
    "$m;wH5c8|7^JoH&((iQdiPZf~<63$MQdFyK><Ik~EwUaMstgH<dLq#|&X`cn^@fu!%SY7<3m>g4EnouFwS-IT2b4^uXxH#M|2<);sF{(F-FMM-"
    "pHN+T4N2t1h3-(d4{GJn!MYy7+pYi?Urabr+s5d>C+Euu&&75}mL&PzY80$DKij}<r>*hXyyOHEwN7?8MNHa3_fy_Si?goq9^c6#=EL~uVZnVc"
    ")m2A=tHfBY#+Rt!g$T88J}WjH*HR3o2I#BDlOdhQq;J@AMU$gO4p`1|32r@Dhk6LgPs9b5@a8(EV}`T+0|OirWidE;rSRZkSjywffO^ScS+6-X"
    "ZVQbuHb0}&JG<w|(yq6gd)J+quaV>Cwncs#LgV9G1wmUI0{xYQEgY6CL_v{LT`9~94!HDwhv=!0g1kSkAnl&eEZP|#mCe7+N|<YJH{@&im6fXR"
    "=d3C!=LW;RQ5B~kw`_9HMyrqa?T7&K$ft0uB_qXfL^AhfP*LS%4=G>znFw(SPMhs3^Wxj@kf0Ypm07C-cep{dhLHkI?xUw9Xx?IXQ+_B!I=zs~"
    "b5)Zv0_hv$2B1(FG3IxE{AOVFnmIu#nMK%&oZT6tdttjGTYDl}LFs>Ane@&WJeUY!uqZ(`f(^hN$agWS(=3Vw?(O;ENV(0YEcABF_6<3aeebMi"
    "G@~RQ9mFfn^&>&R>Q4?ih-vr}H1EQiZ(FHLS9BYU`*r1>BN%EvRMXXZq)sb9PMBZJzqA9TObm@&g*45=vsm0F-TsONLYJqsC?z{azF(P)eDbqb"
    "!EdJ-jJBWw|DmP3L9Un(-(B@9mO@KJ+)YVpHT;^X4t6XX)4{-fMzhm938}I4!N5V5WF-~lq?Fbdqc72O`=-fW1jY=BwnnA%{z?!=Rb1_*_Td8A"
    "F``&4?X+SW3pOXuCjWJE!jm3k6+Yur+bUoqn~F()27K(GqfbJ<_}Cjk4w}J@Se%7MCSm;suA)@LP&7H`)Q(<bR4>$zr-{Y*t=QAO=*|k<RQ@FR"
    "J#R;AY_K>OIM*h6I_I9P&|Wc;uZY5s560#l;3lgj1k;(-67JC=G|wa^z)t5e0$Ev&nYcrz1gD9+ij<X;73`v}2`X8w8%G1k%iIG-`R>sjK**XB"
    "QE_c3hEdg#-tT5J`;-%JTzG6r6*o>Zo~Lkhr)UwfT7UQ+7E%esiP)JOkv#tw;6=$~yF{eKC?~go$b<xa{_nA{H`O13*~G>~GKvdhHm<nLFhiaA"
    ")Vm~x__x*A1q4)-Z0~FSM}!I4S3e=9s~Yf`RnxoslU!>QD*p{;=N{Q!+=cqM&^Un5mW7#iaU|ZjXRFBj|Ag*1X`_~S&Dy=ie|_{v{i*t!Hm2x0"
    "t6k)Pgy*tkLntY_GUP7)F>fZ>f%&-qSmWQ%gF2bKtLlKX?pckMht+0I8cRDTeX$Eq{;tYn)~31b9q(Tugrtq17UASO71m7uJzuWkuTb*=?C2%&"
    "KzmLmqv<uMQtsdm6WTE0sPynv2}y{&{v#$B7t->POEARWpCgj7=<QCXC!BaPnM$D@FpJojT$fZ_e61fVF^OM)L<#Fqpl`!QS!rrcz6QgwotU^k"
    "joBvHFcS#^KD-iyDVYk8F{M$M=uSwxRIyEN`m6;7bM&SUMC3J&jn+qPZtVvEj>uqk4T)TbsCL6=`h|PX&MyV#g%Il+XQ4+wNGm)U1-<QX0Z_bD"
    "3x4%tp)(7VaT(tr``_c`oJOHhB%gCO)jTVyV9fq18v8AoIT*L@Y4j8H$a7;t-Rb*zip__389+c2eQM<zY2u6C8|YY$qH7idTPoC>+SOn(2SWBj"
    "<Dx478zSXSU*yo-$&;I2iIZiNKEo(clP4};KRw75Zx6+VSsfw>jb?OHz)vB;19*BkN({$Y`j|l)TC6}zW!!|&>x!xjGzN@_LQLWZ=EcYY3I;p$"
    "$W&;?J^JVB3gc~jY&Q$%5(zx+MjpY`_yVIj(i~z_O}2qCJ?%@Pm|c#f7q!{`WLkjq>q#J+^bY_&axqf3Ex@hn(np$L$tFNgU&1$CO&Oo}!p<#z"
    "UqG9fjGO+}RxLNVd8Oy|e+glQG_hgvXXW>Cek1;*^rt-@9(NttEKK<g0Ct9n-$!8MbQ#-NxIBgq#tzr6DHM_b3&K80GILb2qf#b?qy@u7mm#(K"
    "BtF2Sk(iSlTkICRCW?C~@jQdZ<s2l^kuCKbvso6%_0i-%+Q0of@u$HjUDPoaSjMammP=rta4xCzhX@T)dqURHY-tNB^*F$r?~I?swcJ~%YZz0W"
    "$}@j+Ng0=(FDk(4WfdFrL_qJdI5pK9u(IY>B}3|jDZ&K%ELTlPB0Mu$72?^UZQ^>G^b+lX@CMaMhT`<h@u|&50$I7MBoSQ{ch2qm#z<Zoy(`tV"
    "mrcZ5QLKu&-+E@VZuL^{C)b7DXU{puHxO~Q6`&P>QC+{L;xH=}bJfua1^{1rJy!hm9i!f1yZ=yd=Rnt=J7-2lK-q+IE(DaDO1NvJfYUzm96ak-"
    "Qabqw4HxK=Ka|%8@ibbLU<%Y<(n<di`>vSCyiU-;k8oSn_u!5bg`;KF0BS`w_bO7e(4qLc%H9CB9|j@J1jB3qE_eibq^Kjl*ljo%aZ%kNx0xg2"
    "=I*w@8kt*%4*;$ExbFqsX8_+dYbREUSf$e@r#kD8u?T3o?7EyO&f+G}PV}fNS)tAYYh>#!g#0$@P25Y@`?b%=V@=()$(9UF6h#&k#`zAN0UbTu"
    "R#04QW83$$c&`kp=Asa4c5wdf_beMA!YS~J+!;8=okGU%A)wqs3q;_Uj;hc3Tmgw&<=uT-b>yO&j_0&96oLv^DU&6`lcja$I61k*KhtH7Ihys{"
    "k&0D#+!_~Eve7y%xzfk~(r`Lo2XtWgEw9iha<V@*eOoV}3Z%s~gH~2+Ul8Q$PrG%w?NLV#;>fAcz!2~lRzrcXOBh#H`DR9q3j-`3@UUaQc;~dB"
    "D)Q6LZ24-F-1|**<s)d~yg}s9q5Hb)5JnIZVb#V5t%F<FW(}0}%H~GWivChZAZA6dIhy)k(LC~4Y}$?L;CLx^AAFw>ht=ppPP)~JQL&-UO7a>2"
    "cB@U*K!QE}?$WTbU$N>$eY+LKSBMn7;kO)KN?w{#o4*qtfl{a=G<@1+)pW~WDporqhX`syMl?TJAE$pjZwDL<o4mF?g*Jt)(vWx2s&Xi7jN*19"
    "RSR|Qi%YP*y4XKxTF=1cDcbit5nR(a#t!<VM_)CHlUQQZkw9!RlnYm-(9HkXD`JsLXg1T3gRsXn=kywX;I@GAbu5<jf=sN0-thK`<?t|cNZ@BX"
    "H^!<X_trL9KG=VfN0VnPT!fQgaCI}Is_~G!vGID-^?gHlL8^C9n|W2dhBEy9{=`0?T<v8+_I@Tv>U#IhoaHj%h`J(6P85$Ul`)fYc&8IDe7DH6"
    "jVG_N${k=kvbesT2w-m1L!(`Pd21cd(N`h`QJ|}+h2b`=q&z9@<P{@o0bBS2hzfeohdL4B(WpJ##M;xJUq4}lH451A>rIIrTLpKaNUc^aY!oSu"
    "Vm-4&FvqMqW-tF3b-#abFlW9NH4LC|dF2PX;nVfPO>0%YG;j)9KTK7TXRan-z#;W0PKa0|WG;DePIjzg)djuC!8wXDha^NK(B|PUJg`+%uAQ1z"
    "9E5HwEW$gUSCX=p>1elYUnVbAmB<gnDYj)*OR^=GViiS5<1~szI4U`H3yOz@g~#pptuSLf04Wzc>!Gf<x}E@Rr*SgH5~i)igoOY_|Ek3W%Mj~j"
    "<W)5iE(%yBU0Hp9)Fa9|?(c$zVD|}wPMTWqE}j}KO3t!(M+MwF#IaCIV?ICayDeYZ+RgBi7i6*mkS&nLViZD|Y1u{#XusJn`Hjz~#0x}GAqn35"
    "Nn9*RmEnTLQ{mUnx^nn-(<B3!qvr6gJeZq^Vl=d489f}5lioWxe7Zy6eb~K68x4WL<--ybk~>HPbk9^RsKm5Dh3mhgH1D0CzxT(t0JusQuhOTm"
    "INNPS{aU38Rbxgz!8cO}OMD}Rv1D=%AU7C1Uy1QOHvf^;CthyJN}UY3(%H&*ZJ0#L=ksIcsNn>b;E*cN+oi-{&J)hw6~~0XM5=VwNzZklcE%*!"
    ")MxkS_OJ3d-2bi)BED$}W7(v&0Qrhj_7m>67T2wX%V3XVd&Fg3FA2plb)5|3$3*zZJ7TP|YqC%3Px=;qg3I@pAD1DvIxKzyX2Zq51$St-=jH2C"
    "cs)0=rSNy|1SRX(CHt!6d0gmt#U5QRhK-fQ%ON?WV`itfG0B>y2d#XvU-fpSUqUO(HHrNh^6(<0H(Y83|9*M1a3rshxKchI@8Vdxb9l}xZ+fS;"
    "rVsCI)(V6qp<C&7a@*Ib450Ymn0^&#E(AJx+)=dyKJW7ZfOuMXi`lp;-Ybn<|JG&O$60RqA0AfK2Da)4EROT@DabT-0N&?Ux2(X-#viMj)VWW;"
    ")m=azQlN6!J8u3)<fT}$oOU-14`S!1q_GwQ@&_jb0{YSL%Vg~9h7srrur-l>zals%IOjg8oBnr8g;8NPi*$t`+SdIYWPL%gAH`&h4w(50@!)8R"
    "Gy6vZvRAHwR5;jzCB>DU!N$^L7r@Z#3zm?0v|)6jAlr8aK%CBC@$r-ZKu@=1qi3xt{<Zyi7>ABFA>6pkraUQ2I$hP|us_OaMI>cYj)W1Ed~yh}"
    "meH8|>DtAGy$@!gQ~)mCR060W-%F*OB-^@^VOTXkMlC+R@+X4obJ=Z$%?#f7jmTw?>@65@8Ole34Hy?jNxGFR5bK;y*E!!_wc%wh2zGGZAr?hQ"
    "cc;s685v%AcG;Qm4@y9vT@k>_zAarDTF(2gL@&j*e5X<UHfNYRtJeF;;YNdCjg1g$R}n1K&PK;J={zOVNJvTe<7^lA!yOf0Sg69=&AxA}mK$;A"
    "IedqJVpf%Vlm6}Q(w;=Mzc?eRJR*b_0l9S1aWljL(rIPG|K$mk=TW;Ru4YOwGb;2Htl&$8W;HruP6W4VolJQ3^RN+zwOj{Pg(wvoBBeWZJoj#<"
    "5RMX5$b<G}+O7rQCt(A`7q!aN>!Xm3DsN(>eoRJ(E%lX@!*0{6EWN`Nj7z%9B)x7fv@_2=DckJedK;0fyZwBgr;o2!8=~PJmj9}0LoH&R^`jjC"
    "pq37Hje7sIV)^^Lp^@$wi?6`fj7l-{)%cWn*DN_*MTAxjoi2iKUooQ@Y#C2-U3E3#8D}IyNuGuwTRGnV15?c#rQUdK1M70RY4oKEWlK+VtL}%i"
    "^uI`2BrAU2GV}kMaXRH?%<PhB?N;%0o3u1J?efFSeT$PM+FAy?@K3jx+CQ-k{T+V@1?M73qa<L-&5DA{+Dr<`ftLoY5#%dw<^#VQXT~ek>UMi^"
    "z@#yZMmc|??{j#_MY6Z__R@-kLhwTSN3Y7d_qyRwv<i5XPd!s@Fz(%#A`~wfxQsmEdW>S8K|fLoJ6Wn7hc>Fowaa@j|0j^0bPkGn<e5!9>G+ET"
    "`w1t}d$Q$}C#R5w%s^n3>S2&FnQt6C4Fv(5oFmuu<78%{7xmxus-joJ*g;(q<dyn1FmN7bcFN+Pxd%qsTCVq)C*&)@;q7giLk5Gd)aupLHjs%6"
    "q*@j#ty?6VL4q<&6-%y&uXpovQG5*NO75PM1BjGvMcrY$He`Qc#1OC_>9uTTFZf5zpSg70+eqwuRR1<&$rvqEkf6+TMTwMCOAeJCAx!(S>U<5~"
    "QF-D_-5F5nx797J{h!Q7my0f-rVB-BV&5&xS9Zj<*W8-}g&j7xd%Y?ERepo?<ak0yJ`6YqVh^vM#9a7d{dx^bg?|PDjGl(s<x34GsAd2j_o$U^"
    "vY(@ao(RF_i`Y~G@UB`J!BE`j1s<r0d4;^?`K%!f<eG-`-2A5Xw|`9ozqn8$fw3BiVGqGq52ci8;C)Q`@^2bUp%<+CsvVgw9mmSM=<9dilF03*"
    "R-a|B$Bs`Dxit2&NrHgzY=)ga5|MX7D^&8Dh8`Djqf<4-#f?N92Vp;7Hu~Io8Xtfs(s2CKTff|XE|Kn^0!Z3A%xh>pF`xTFyuRlUBS0#52ryuU"
    "BL(Pb_0fQLsqk@$TCe+kM|h!P`>5Fv&dy_cGa|-7`)+zmmjWlUn=w(^fqki-0zS-47!-AuUafAy7<{)+Hf<JG_{vaS;!j!n0uh=)kJ-&+Gc<t&"
    "uKAs{W&|ZRqc={VmOrd|(XTQnE16(BW2>tpwFLHLg)qox>FvEzfX%WkigvNNy=aMTRafOf!$&Tm{1r_g)NjA*dVh;^fLyW;?z}{Ox{X!$%7e#r"
    "BHn6Ijb4v3CTvDH$}=~mqoUS8ewJ?pitod(p_%}B^F)*xH4znA+c*F@$V4Lp07DQ7R3g;M#VJAayRkE)=gmz^vWrAd<;b%z{2HZ%3eXD#s)+0H"
    "Q$;ACom7Rkjw&ANokV_Pr-`K!^tPuZgi5t?N!TX9GfOZ$6EBI@vnwjLo@)!j?8r*XLzJxdu2NnNwUG@0bj-u}s>kmn=n?K97;+|%Vs5;api$Z#"
    "^UDwvV>p+sSFa`*=D$ECDkp#2mXD(a+~L~}S0i(Q3pivvEj-MqTb?1O`((#aQkM-mLuMcV=D7svSr&BZWr;%$Z+<4E$Z}o8ny!v#*DuxYMS^#A"
    "4+w<YVI8^e+^vs4C$zy{X@ZsvPekV$&fF~`H)Go9YTF9V0?tz>{@f2}T8JdNUP5HIZSK)~Wj)g#bfGk>HaQNeJC#2c14_!_J<qsoi07KKt$O+m"
    "$;>6EhqVKa9Eeii1*0gyOJt)Nb5_CxmU2vv%fAzvvDgNmW`|nt0@uL(TuGmCG*k@sY;1BL?almWvi7DWA*9GsendEkJj>>q3*jU?iO7!EDqCf5"
    "<WZzi<b^!jGj2%ibR_tL?=GI(fu%$e`q%mbNJb&<tmYFNi6kDheXz@Puujfl5x-E6T06c%(aX#e7BOIbY(H1iM_|qHEy_c^ArrY9J(8STHIXL@"
    "6b&~UTWI#8;<06fKnWghJFf`Qos3WdPyRqzTDaWqhU*64=?&L89^s(+D8{lxdy(<>|41WCojAr;sqhC11&(W$rei%2yI!n-)W6-y+?l$bQSXxF"
    "Us-(81HS?$h-7>BH4Djv%mZQ9>&(kkQN~DbPbbhNGG2Z<!r#6T=9lyj-2cIF@6_q%N4|uoNm}~ZKvoE~^;EQUYt?enixXh`1v2X|J51!aQp71_"
    "qG6*GW=JE`HoIbO=i@6KTU`cext_=FAhg|?{o6%qxIuk!wZ}oY?MeM8U)`>Wd&?Vuj@p}m+f^CBLOe5BJpSq}|H5FinV-jQ07t0AUNgv|t}B(J"
    "Qk!7WPa*2M0a<)^vML25(bn<-_8D3@oD4=MLTVaRN5pYYu*Q@4w!8L80$o2#!z<`Lch~Ia&a5Uu&duTcIet>pf>TiBOkoi+b(kPaZ9GR$-1{a3"
    "*2!fGI`L)9j(dsP1-ru~Y}3il`okvHLxwynGtu=0fL8jynlk;r(K#T_L|)8M(w*d(^+g)u3$)x|B7YencjqpFtp&;ZekYTuu3F&jTI`ko<UAzv"
    "zfLn&y;VfJMF!MOs>T|c;~d4l-oDh{IC-GQ=X%z5VL9(W7>cJU#M<u=3qL#gv!vRd3ZJ+`ecAAT18ExD?%|N~SKxCsO#k4pvk`<c$Wme*1yepZ"
    "^J<&a4O^*WYi$=}hOqRyr{;%(Z|bR0bZAP<haJ0520WsyHpzAI=AD#h^*ZhGaVydiqT{`wWV-V?c955g3skc-YEPA;;O}8=QkG=8+@f$(@Rt*`"
    "pynjSp+9}KORY)WQO^nlDp7_zO>TJ+5?!SfoMecf2Oec#dBl+z>M9E!F#TXt)~HsZOR^#29W`+cUI4&%=}Vu#1eoo-<qrv<yb-<v<V6l+=7-hR"
    "Xj~|4t<4t?=`%LKlQHc>=SzU-V4B#dma-nUpe%_vK1{E(sxMf(fa^CB0?~oqF%2Y4la%}cbVcf2YqIsLrWiiPD>p$3{Yk%`C<VJ2-1NGjFx+@?"
    "P-$ge-N-CSlmxCOrad8q);{oJBh<M3U|eE_8%te&i=aSlC(@j!t}W5C*by2*Z_l;U-wwu5zV1<S0TW$voP?+g4nS>p>CUP9$RE3rlEdr>U$5?b"
    "@P`3MfeqjL$<R}KiYkbJXQ)&&o$Z<?22{Z_{E<rhiXSN|axNc(FAfJbH}zSGq{QNkG3zx_JLGeDb(*C-;hs0?kSgrRVz8D5iUw}as?bkc2qqe4"
    "pB@pkIG7E%Q2}$*CvP}Xw-&z<q|w^|wQYpMEaYZn*u`O3b6lD7FuL{OW@1l17XmVctUJKY?Ruq=IxDAM<eVr<I}zOIgxn6w92z5rIn{Vh5ZI`g"
    "*c;H$6$7X{6hG@QNu608DhO!!#e~FzAbpkA!)49)wy%dakO)m&Fy5w9GVV?4a)9=cNoH+%dnIeAFi>o%7A3-Rk|dp)VbaAml^P8=nV79~p*xuw"
    "e1EJbTo6LVT9dxQ1oXShgn`OE69ecucAzoZ0pu@uUvZoYGA-0#?jo)8f`bZ2jMLO&+VoX05(eF2m>1BDrBs-AcPHHD`&z6>+^H01Pyl;<caqJ;"
    "#>biEik3S*DcKLt{Qym_Vb8DXy0x)8e?OQgoimPVnj7vy1ICA~oB*zkI`{^oWyRI_ox5gZQO8>mhk+R4X3juRPxxF6v0X*^s+#fKx%?D6kP?eX"
    "v%0S!z3tt8e~Q&l&?&H;yV5EKp+)l=zKf+UJWFAk2#G%%5ee#uvUzakGYW~naEsQNrTo0*BCg1l{JZo0>9W!od$?;vKHiH`D`rT~InX*Fwg5cp"
    "JfwWO(mWS->4y-~SY?-EBqq`**Ui^3VGzx~fo4U}_6)}tnvOp9xeZ~ua8T3j(#@L7YoErTm$?>N^OYSpEn<tF&@M=YvZcpB;j8h;qEnOF0W+Ja"
    "X(P4b5w)YdObFOI`1I;NY)CbQ^M1_i$<Mj#g=`W$11Jr}iImb0WE%5q^d{U85AoWW)+{_<IlyLqiU(4S56c7h&6-xyKtdO5Wrqxo*mj)zX)#>6"
    "q@+CEXU;g6LcM*udV$KCB>w|R>pUElLGxY$Y9TVYkV3C2sLg$)Lm!}JJu3q+0q&A4mTYh#E7jV}1c@1C0~H%JCk2WLryG`nW~D15yLjK7k^n-U"
    "?=L<WB^G@6?%cB**jcdSQK5_$$Y19X<0Z=7iV+FFun^8o!s9wb`H9)ghD^~32Zm(Sazq|T{H)0v)&7~&v!2#v(SQBXZI)0-%|>`9hpy;MxX>la"
    "P^caHFB<eYIOg{ovBktCU;oA;SjL9Nrj;5bjuAdqIXG@e?4PKq&7s)&?$l2Qt&=wryj-qa5ba<$R|ewuKL^oG*m+9LZW2ibJUJAvdSPY-^O{Ak"
    "A0ExvN#+D(&{OY@X$as7$%_R{%=-d&fm^oBUsc|C2OcLM??{;KJWdDkr~-#sg4oVP$}baNQrz}(X<>OqDFG9Xj##g_-$JJ#3}e?^2@Om|gWq>w"
    "zmDI53N5oiiW$h<wmRNhuJjw8ccq+W6?3#O5Ln15BMG%uE8ub;cYKgW`c7$KzZT#TNn&i(cfu`Y*BOOf^k(52nc8;1$nr_I5OtXbiID#q?{){<"
    "9)#<#n7cdMf;xF<^k)j8jqb5`r$>V8+};)9FQFLrJC%|Tk_xn|6yj+<jerxCj1Pf6QAyfjEBo+|^T2M+SY-;!+tLGT2TX8|+_-)+_w%az9gN|s"
    "*<9Tu2`<?A?G9V6Owb-UjvH3RrpmEmUTV~+p;s|A6JmKxv0>>os9i|K5SDnXT(+HZgd@{IikB~Lu@!Pq>RY$G@<}Aq)#{xGOm=*mkWh(->C%Ep"
    "gn9gU`8xWx>%fSsrV$cJqX&X5+L1IuLv$9ZPo7AHX^9OAx^Fb{@6J7d_+TuynVIKolIpC)T7QNzfSeO}L-BIIYNNYtCL9`Evb%b{X+CkqT8mW+"
    "pry$Z_#hNpKd!Nbzu^=J&dz9dan853hi{(sgL|L+YG>lR#aJ=r%L&u;XbT_>RiWxw;dmGR&28JVW@f_<@SxRZ#mdVSJeXBGl`;-*Jf1v#o`Ael"
    "WbMqXg9vYc7M=PVU4Z%o8X=<;+kQ?V2mNuY%qp~Ug+k5MdJ*OvTs6k?_&DDr!@U@)y2d^vt8#GU&y}+&C9TtWTYI=HAGS3<5)H7RIiH>ncjoGe"
    "m=D6A-g-G>85@dirZE?rcYTq5(oPc#9lClOXk1=UNDeoS5j}*AO2!7ZM3PtxGV342P&^^x3cSz*!ZaE*<+jPvmiv8q9se5HMkQ-H+OpH683RT("
    "AWJk4-E$3pHWRvE8mfi3^e(nSF#@dht1LYN0uALIabv9>_F2)db1RY2XoR<I8H=%wheEr1`pE6}mub*WQUrL<rxc;6eVGaJf)0llH6m#2J|eCI"
    "I=Ei;>_$?KCObh>ytE7yJIid~67uY(*|Bd;CK1sA0PuiQO}<mMOkY%$(dU>G7^DpzNUGYd8n5LE|JkysVK_ann*juGNH3TED1gTKg?J4BJSjQm"
    "GH<y{1To-NadpB#4O~AvPL;%-+{#;DdUp>9!VInOve#D7A!;S1y-5RQ#!<*qLKHlgwhgr4f?!c-8#piWb(W(^$daA8;(i2KhXuvas5gGURL+|X"
    "%<0z1kGekfHJ=KvEY*1tM+-FGspVIen4$lFL<#tr2nYL+)6+?rkR2a=@7ba<n6*t-txHmDOl<rP(F8mLzorVC)>uL6!KP|C-T3g=MI8nR4FBf4"
    "xs6A~+lm!uyfI&`&|y$!Nx)$_pVtFP*o0D)yU&13Cq@RdrQ&x&pTumA1bEB1+6y6XcOp=Vl{iNquUiWNe)e$kNN|px8_Z91$J<sc2DzHW!2K*X"
    "xONsbMEAy;BlOt;eSn<W`n8#JUFY+=VN%(lYsa3OWH3M!GFn+w_Qr#0IcucQI+#qh!2w^@R#VX8dbSI=01Hr$G}CG#l2H6$Z?(~9?uqwAMsewO"
    "g3#b%U7Th4oXt#IYC_m1YFb-a@~peC!VU*n9Fw@^z^XnX(YsI<9k>@bxD7E2ndfkaXsv3M!&l?uoR2N?`cIwNKnEP>d+PzePwO|oO4~t=HShw@"
    "=07Dc8d;5Es%7aRraAE%lD!hxiwCTi9}A*9dN#^|5}<*Kg0VU8yF@+R`rDb=1|>X7t$|ic&87!XiF?_pX60V3^ta~TwlzYkx&K`zbRwVNtN2$t"
    "^T7WdOTz2~QFB%l*X0`EQYF5QOQS9rDPfUbaDH53+crx~=gf;p+VKUR)KHW9ZtiyKQ?WZEXvds6l$SJp*6t;o6G3z)+8F41x_d590$zghx&A#T"
    "l3u>Kka;3`mbY)MqVTbMD9+|4VBj&LH|+1WAlMT&dtSBDi=X2{0}*rg-a|>A^1Wq)Nvw(9Kono^GLr=}V@6shWUoP=NX#Kh$w)m~WNj=BgM*)x"
    "c|dqp`;T?{+mbqo!ADC(IY{vd?(@(tYrYj4U#)!GZXUxMpl7Ed(_McSY{f^}FVTa5?A}42#7F<I)K`qpG86;TJJbsm1HzBSGikvRBYhEZb%*9w"
    ")>(7#O0R1|00fFJsAX{Aej?QY%6AVidjtG=NsoB(Qm(}AwNb`q_3`p;jWMfHw7w_$obCAWNayLC>hUXf<caYU&k31_;N@L6n^~*g@omA5;lVAZ"
    "97BWdFGupR-84Tb?rM4wvsRcgZNEXg+&f9yE#DZandfnhG7+q9k%XCZ)0ze1dptzrGZbF`qLRcO@vRqh7_@7s3NV91k`V}k{z7%rL=#Xuep1cZ"
    "xshH2-~!zrc!x8^x&;Uk;c15woYCR<jOXqeVfA#!=Seq(yE}%peYK9_XGRNt-7D2A4;F@W;9Fe4^KITpuUofnBA;wDFe_N`at7(b=ow>&yLqv1"
    "8>vyTXUho-=TZlfBUQO;<yWFA1r1yI*p^xflNV-I5VvVLV4+(GdbFX1SM?Y+^p-b;)4GB&EAm=(7lEDD+6(s--eh~(160#qIFr9R-LE^GZlFSR"
    "%iaK7c6P5xcJq25JrJSUL}ySmJ?7AbI<(Hmtwc+)UP(Os96l8G$E?pL3+Cpb_dBq2Mgp{4^M`~~p!kSlJbXYv34Z|%T1kKBw!7{XL*KqxlFVCd"
    "ZH+<}o(ETWiNWBi3u{BaSC&9xF`o&z{%Tj*)cyb7@VgdDMW2-QrzjhN9ycv?7p1ZGi!`i9K?JAjtoen9U&<jtw~5z^az8k$WIemaW^?W^)^>g^"
    "TTrlYk_<zh%0R%j;jO%s3^B~4MBE5=HyfJ<5iC;JrS1i$`{7|O_eoL_W-jZL1zf5BC0jeTqNQ51sZ7`!1M8wx0I@@Cy<XNWTnM1CXPTBe?CQsD"
    "b?@#acz6(r^&S*rW~NPYBueDzN5L7kVZv!Iw?62__IUHye&80iNxlXGy8hgEFU`j^u36ckHtC7yJHfm0kp7Gf(mnA?F99km1bJ^w1>bO!az?_<"
    "a`i)&16>z(7>MUP^6P9{I`DWt;cO)kk7R_e>R1^y_a4-OZHcn*oAMYgWcmJ#2%L3q(YPES?i<|K%WQlULAbful>=~mc5J}ihL}-y9KY~Jx`;Ae"
    "tWk>{*#;+>#l6^tiY=7j_HWk>VlAGKp}F&OLpNS+Xb_H)5}qKBX&UN02VL8Ac-6_pikdx)i4q{wZ~6Mo>|1r+0F#_exbl^M?64OVTAsxfR|Ezu"
    "w#u&Ra)A_(l3wOAvtd}_1nm$S9qe}Jhas~9nqd~eZRwBP^gWDjjzMakWB$E<Ig|yo^4opoE~XlSU^I|I@j2Ia>C6$C0sVcX*R_x3&+TG#1y_K!"
    "*!gccEEO8ABzHJMK+#e|FQ7~y%33x_ulpzu9WQ;r2ms3AqKXZ-WrmI<T?ELg6H9oEMrI}wx!qBY4B`|dH7zDe<c>az!Lp{9=5s0p=$ZP@U~CV0"
    "9V0NvY?{qr&l1HF5n{c|EW2UClhVD2*TRAx;MC9HM*!KWRvdx0RAk%^CaDlHD^*q>T@ap$QdqG-rnuG~#f*5J?bGuhJEc&a{A`AvxL2O0K@#CF"
    "HB+aelKif;i%4-zcyRx?BD%ux&vELXy{i${f-&PipnQB$SOgqh0li$w1LYLruVvb@kUtg29-B8&MsCk6Tl@K5dWUhq#N#s|_|Ub#t68u(`Lg|m"
    "#KxxWoh$HI?T5~;G>Bc%W(0m@vBp{}PuA|NugH4@oN_|8>`gg;!_Ozi%4%>^4Q9ozq2nd|Q9>@wn_-Osi&uH&wmYC>Qm6sS=6jnT{bVo{QdnH;"
    "qGkTZ8&x>j>0_Y4n53HJrw{YTsOi~i)T=f+b<{Ews>fT<_61^+pw2gU)w)jY3hI97b6R(sizqxj<-t)ZO<<*!<m&wJW7qiLN5RHej=vQrJ>H`("
    "IzakjpbBn=Wal9i*fvtgqo>A193`%|I8dD2t-)hz1zQE7?(03FNDSr~<16f<e=h8ZA@KVv57!c+*AIc0&B1<urEtp3_;6ge0=b;t4UKScbb~lr"
    "FIY@^(M9_qY1ayIgv`T=ZQ9L!IZeCHe`wyZgLLgvW|J|R`e27a!sG(!=d$<*1GEZOou)}35+Z|y2*Dj-v}*Qcp*YE;S?FZ3xOTJ1twE0LFget;"
    "IwmK_R*7fdut&v4!dOXiEKI2ox!f|5!rHqWyVt@h&ySxOd4i2f+qlr$T>;PU#taFxbUWkjP53`g7gMjn?lT!c1~HoPRoh?8CXAA76lIxB{ZCsx"
    "03=cA*(}GW0#m*hW2e<U*x-nKfX<gbi3zao)om+(<d_~EG<1v1!nRKQW$gtxXHGzE@WO0#19dlaYubri3<hk+4t34X%9S8UP7{`w`Hp!)4inX6"
    "(-Fv=Dr@{SCL4@93P%2;niZGKPI9s*SD4TK40fT%tq5W&Blbjs2)lkT!T-$ZP<oSH`qd<XJwt!Ah~-=FEoWaTyV2@Nb_N}Xsch!s(BjWLHefS8"
    "_*bB6ivxWGuM2^}Uu$e~3<PF+60j+;gH#00TYm!A?>`+}>uj&DM5C?}<w)(>+YDI*6whmsooAHEesqkO<w}OcJvsP+*hl+$-%BiA_pu)ap>BA5"
    "=+9#~{3OqgQOF$XmRa3EIt3|=M1Qd72rNUupm7G3n7YH4|1q>`EJJ%st;JoFkS&do#w47-gJ-e;^lB!k;{!ABq<10DLR_abzpm~u?tD;oWrb%I"
    "zvYzw7Z{I(#*IuqC@|XY5-dA~-FoJt%J^^RMv0>Cw%eU)6jYP3En!=meUM%55>Fj3wR%!^s)8oYaWT5uOjb9ikyQc^bSu3NT~J8*ItUOHn?L%0"
    "akO<!+{HKx8lJ2)WZ0=DSwt@fpWG?_DNp48CNp7h$iL~xOCg)wH<~|6z?(AV%?2pXy8}U9=la0{#Rj54-Rz<EFoN~nAfu`e^Yr=52|It6WMfUF"
    "<#;vl-S2ZR`)x$M98=L!?(Wh)U&|6F^W=*+-uicyJ=_8j-$+yOtMD^teTx>!<*z)`5mflD7*i6reDFmX)1VDGcFdv80P7<f1-^PvpFA0c`4~^2"
    "E@NN2JofBg!y0x~E3C?Z1V3Vl&6p%vtu&&b+=Za~X)dIDSixgIKkJYeh{MU*d|Q)V5%m8tYuU6_3l6|J@+2pOF!*cHufCEgu1q{1Qs00KbWxVV"
    "?kw(;Ia(FaRxm7Vl1&z(M5xZEk=%bNFAJU8FA4sahC}K#<~9Up*1+JBTfpgA@MQl~IAVVUlnx?*u9%W+l%9@qg8D*Ol9GBFvzD^JbQ3B!+o)pE"
    "jR#~@`)XOj*=_DMkq@ZkP!lYGR_>ebx$`zA#0I|peKnfbR!el^+D|4?yf)ZTgK^HuG0~R%$^C9342Y1Gxv$!O?jp<-CaTq?L`uB5#Vvac6x1Hb"
    "aSgV($_yxWVN&_`rW9-g4Y5=SSq|NUE`pJ&>fO`dt}EbtS#KlQ^Wna<s#3yv?-t0$pI~l|kaWr-QEE)b5XGR-M1C!9gdDIrAA=;p-2Mn(>^A{Q"
    "P)DQ-t)KEqvAblOJ}-YQD?lB}fag6Fj1w$;P}Nkak3AV>kc?Y<Ltn7ZW@{mkEzD7r!>SZOGv4qH7kdhoC_FDjh_4R_vPpucMY>xn10&Uj=`WdZ"
    "DFynHIUON_5+6U64&?&24G`&{eypAbF_=chRHNMhOvyBfKz1LZXwfsO-Da2i1OcS%sZ3D@=|K*9OcN4p35A>n^J>U+E6rDaC|QcV)Sm#C_3f48"
    "mXP)M%fo~p-k(#<j;7znEe9B{s3(`ke;mE2w&e1LcT+SiwIZ`F)3jA}ai3p!g-7(m&eW0e!F<`>!lAePy&C`gQ_}>F=l0*4o2QE5`hCr)b2~9n"
    "1WCd>ykA9gi~J01fC2Kk^M0*oI!YKXJq+7OGWSLsOupSvq><t=;@`ElTY%PBKIzITP2VW5<58#grX5aHo7xR8etUOFHwO#tdS)}}TP?u@_qd;|"
    "a{;#Lfw}<i6y4%GW`5k9*$(fSXW_8Tfj2H?mdgLlA()XIDKXqKyjbjp$oN<<XtH#~J+4)33ONV{de^SXmvfMNu|#(S7I}8>k=F*6UMsdb6H~kd"
    "POZXved2?ZDTe}a7fs#)7p?B3pEwCGf->{`??z3Hr7|)>m!moWD8pzo@$56sB)9+%swc$qloYxpa1}mPchEMUZgn#+G2}0FvBxiW(mx89dpbde"
    "Zw1XhL28bgAzH3enJi^kJb+X7-uFxi$FQ)|k%q|wUsO_EgUa1<81oOinT)Z>e>yM};uaT6Vt3|LI<Ry7cgs5(_irppykJ;!xqLsh!6b9fL!;sY"
    "jbP45rQnGWoU2};I1b>+7#a9<4gg|U1a;bY>gyo#C!<PO8&%uPfZ|B)avFJB(Y}Hd;sbiNHh*ayvP9JlT}C6Xhk$%Ig<~34Y^tYzQD^%s1M`+#"
    "h+wwot7I==uV?(eu?7Amwzq(DBNtXo*;&|n<xS*J;xah{FK^_pE=N<{#dAN6)1c7xMQ`=q!LQ7X9wb6wTcs^i`ARf}<wL}+u*^(!M0S52bp11+"
    "3O?jaU1#4=dxfAg$j2%zV+#~~(GYtuvm}82vpD3qGakg)%D!R9g|<U>N02y1q}YzTEu%c;l0n2)#=a+|I$rh1pMFsIX+Bi==*{KuZCesGAoh`X"
    "htO6Qk79tMgEY}jIGt_EW6J3zPc<YI4$ZfdA@k<NNH)AL>q6W(e!HaIOw4&M!O~;~q07h{RORC`X`q6ijG`kcf6wGstBb?eFE+xQhiIK!Jl3da"
    "^E~KzmD02Ke!(1qvJDALjbr=e2-sTpE4hdtQvBEX61@i>EDk#do2;{9=C0Hy6;xAMmntoY(@lkFjeEf1V_C`fQYNnHYv%pO%;JQs_sV3ECmvcd"
    "b26hsRpj^G*4h=a`Duv{HirJ=rp}7`gwadH3_wc5<OLJGJu@?Cfj2GAdtR?4=ZOu~v%Clw-7;YD<NvI02Xf>{lTi9h0}}M3G~5iEj~E8skPb7`"
    "Ps0+6A6rt^CrUI#*SsgHWxL}7WkPAu$BMKPvsC8~#$Nk_hGON_hyu`xQkX%ju>B;$$HMc?zurD)z;GWMm5p%V#<B)1PB1viJ9GSnqNl}0uQ#SH"
    "@7c+`NRKwKWL$1o#$xrV?MoGc5c{=(oMQ~8%r*OIV}&W5<~yq{r~>qs9GC3^(Nq>7V)G<c=}x`s_DAw>WCremjvmuhOEBn~D>0`>L7(6RYL4K3"
    "h1O^Fx~o$+lQ7gfzE||pf~3ztnK4(a{+I|!#~4PRCF8;OdNG^!EHynC!@@ZIF5}0Y+WFwrF6SP118uD(@>MS)LLnV9s3d{pMyT`x87Dn}9o8-^"
    "7!880Q+Ay>O$T~l0uV{<@5R>Ec}kQfDaT64kNkdE8we^<L~Z4)27!;iogK#kHTi#wCHuVl!7FT#!G?i4$tc}e+=R&?%w%JDz*|F4Py)74G?=ui"
    "gw>HHHEw5f0;fd+{x>mgvDKXW;ra&WDve+1zSSydf}{-})EDOB=}SOMuGnFzge6q6i&kSy%au^^ESAfmK>$ZbPW2k_8c|2d@<V$r@XJ3z*$(;!"
    "O`b3vee0D65o^-^0qidAH|-6$*yC&MS)7O-?&nE5)4{eqdH#J~Me(9$VV6GH#7Q>$Q7)0tIk&fZ1;kXD`)Arm3_aYkQ{6#GvL@(VB9HXDm`bSy"
    "pmvzUJGa0xBn@W+SU7WF$NDCeVv_P9#EtIWyHRQ#)g^IVl~(6+7W^M9K-<&_5FpC}01+V+vz`7}l;zTB&IqD4Sgi!YnnA3CC@&r*tvxbA`%WL6"
    "`A_)gTi`O7c9oR5MF0pnXQJ>!GCdJzN2p@G&8PY#cDlV6yxs&ML;1-FP_uofs>WbnqQT}VfeG~CS6XT@{7KVZG+uGt-&MoQNcmpoF(_+?&-)Iz"
    "X_;!yVZMF_wvjZuBOu}0VM{RAn*E8sh0mWP=cf}f)Jdbz?2SN3A0xJAgK_;95OD-Z+2JhN%jS<uz&Hu6I-8LEKNg4ex+>2dxW|&-jjq{u5w%T5"
    "U^x_t7N3M9Oeo0Ps{tO>O0`Cc5a{JwxA5x|lZO{UO+NqmLSwX3Q2ox2jGIzZ7F%e?K2pJE>#P=t#IHdS|LF$@#l%=E&JPb;%r8oR#Omj(-H`nc"
    "ZW3|z)b8GjD4Hk4?1Xvc<Y9Kd7>%H|*rMVi_yy9g8Dx-SkJDr^>;8<wZVBMnaR%hew!m|D;Y%Z+dX#A`U!24{vz<}P2}&7$ELxOB;EpIj^an-t"
    "*S?zDzGRE@<hVHm`0exvmQ)oV*ek;V1Nu3W1*85vb>fS4d@TyK>2P$tll1hzjuf+VOAmRrlm!hc{NNMM<48+HPB@2C>HiIrQW_ca#D^9&{uE0F"
    "LTu^W+zfpg=+f!`#~`2mJm`|X#%|puCV3++_YHYhT(+2^J|i~cb7`DQ8ivsm!;Cm~kG9^`fo@ypB%^6bn#EAKyxh1jVQ=f@$xy$Bpdwx!_mB!a"
    "fpi~Vu`1u@KaMuRSS?`@yersCvADZ%{B65~NsWu-5$a+CmlkMA)Z*|Iy@l`J7btyrJAHf`b$8u$!dYq6NOxqM6by2X?m$5~^5^<9gu|*LB4zBD"
    "v(H&~rA|&{b$u4X)=Q&u*Fd*%Cg8WzwiXcPdWEt=U!v;tUoPJ*x82#~Z3KFAc`sxY3F-a}Q+Hu-u$l6b0=m_D43UJJY0c9ZQ~*9LzKck|ih&p@"
    "($^V+L=Ce*!<psyBJ89oK$OgR!uGX^oMJ9VdXDg{+uMGIqumZYNVG5i1X6wT^tiJM@=etM{HpY(X=7%g#*EGDv4t*Jsdxagd;5s~{Z?c-N7Rv~"
    "mBK|m*wG7nayw~EX3ou8+MnHQ)acX8PS1Q}B)=qs3-|&Y@Arv1@wXGecx-i<%&bu097j*v0EcPaKRdrF7#a0RoR!gcOz4nBqa8<S@^m!IBNCq~"
    "Qw#d`Ob`C{966RMdOp!I9RUO{c$G6lXJz2R1ADqm{oM%{3$%N)Dfp_qqVmtWCl#eK1$6WAW;iVj^N{J*?nZ7YwMx<A0mzS_@@o?2R?iyIUxzf@"
    "(U%q>g6|n5|7kelGBOadR5d_ZSpX6*R@?`<fNanMhUk(^P>l`*u^<?4e67+e9!m+#)~b2YJZg54NT)Q=?BhheKQOwAP>mV?xM<sjq!YB!XaMv$"
    "uXrpN6g6(q;Ks++n(Ng*R%8CpN9@i`vNHbGukAfZs7HHYEd5uaN7>Q*-1im5*rj9Eh!c}|4rGnNyaVE}z612@8;x6^Q9@4-+$OKZGo3RmNd@Kd"
    "wGqVob`f`mKtfIhCeQFUN!MbGiWQlS#zq`A3wzt@A>;t5rPJUMmf5I<Z5?aMSAcy7`^^z<@kA{Nc}D$nsm!+vOqCUgG6^MiVE`L1s;g(7x(uHg"
    "MVlq8Gv9=ooq}!NgeSkA15!JRXjFAeeC5}YflKnDb*z(m#-NG51u5z_o>6ovQ*2Pi3gUZr;S$Ca2>+)Wgg&@kP1y&hjVY@esXM;;T-;S1jt}KF"
    "9s$$zJ%r431@TUmUJce~b`&w4Ro`9%%`wa?GoA%SbF9*Sgn~PGmIQ_T(h{L0O(TsT(4(0jINR65>w`Kp5n`;uY)x{_e=h-gd^BL1j(Q-cHc>=~"
    "&t5g?-6F2IU^YO@KQC0w{I7AD8Jk_rrV~HC|By|L$g?(vR+QSD{w9>azQez@Wo@~>rX=_{5)=`C;u^nH+hhC0Vt^*iA=D|g_g>|eht-r5HeJq<"
    ";G^2w-sIxyTaeQUk-n{W3#f=vh5;kb`iK{^g-&X5NyV2n*b=IN8!;ey<+ceS0dH&NPbqPq^!b@I#|_xjawHo@QpRO_%R)lj7^=Li>HP2=hRq>`"
    "0N&8nk(Wfxx8+FtzzGp==L|RI)m6l5%Ow>#K{=DyZpeN2bE`sY>U#YOBI=lGh)4Bh;sXV+yJX#pxyJ`Y#EQF)-iiJgv?HE_3lm$E7_YZR>5x9b"
    "$`?mW*#hs+YVBG8wy?(Zm`PyKdr1a&8jPzbK$XudJ}02hx0<#Xz``xWUu<U}B6ss<GTx+O%O@yfiXv&*^@MYti+iS{y(5ApG8k(`jpFCa9IMbA"
    "WOAvcOqk@;ivW)#$&4U{`Lx@36KEablxTE!0S-Sb0QpbKALpR%k=gbT>1r2;Ip-;k-gaskLAvdh{HxS|9%lp<;ei-F95~vOofBGl%2S4P=y(>O"
    "k*AQm$S&3k+JjHD&${X~wx*a$2hv6QL(4^FWnvc)cIkg3#E$SWF`xGv%MF>v+NH)mSk(it6+D^(SbcryCN#yuLXQ`vSEc(NDnuP@P_xma+Y}yr"
    "s=D$YC<YRGr~tcS|Kb$(Is$g4gve8ooRz?Q*ANk{yo&5G;Kgj8qunVD6nRU^lGo1Na-xGJuI7YCnP(kcOdAnW+fyxNtN-h>h#Xyv0t?YMIm6pl"
    "JUh9*e3HPeki5EnM7b#4Dw87TjDSFfzs}cc;|;gW1DgV$K~IAUR6wj50Fpf0Maf$g;vSHb<QM~1izT1W$4-(f*~d$3!8jn?EB=GrW>!bE&K#n)"
    "*cd-i<QNA&b6AyI1C&2KE8k=A|Hgt5R+nydAN2~<*HZX%{inm_!JXDYGo1IHs8khth78wSsL2d$k=!JetGk|Fo_Knw-tj>c=EdhQQ7+K63P8Og"
    "+E6859MQAKmeSaafa=@r4?tGp>XT>93@edXd<?3Fdhi|MrjcRmva-lY*j?_UsRQLunQY2&FhC2mlOlpQ%u*SV86jY7-T<)!LB|_kb^6Y8-t?I5"
    "8<i3#v0hKHdxF-w-m_q#9TWd}OlNXC-*?^L5;21s_uL|Oju4q3dC*b1iOmno*$%}g>aB_VoW2FX%w@-hbFtU!aevC>hocMci!esXcZfh_&Lcq!"
    "9{jKNzqXKuT6gO9=cV5!5m)PeR54>$^b@8o8#gKgDdLR6xDhl0?;Yp#eFSL%HLqN6GIMN!H$@hLxkY<h=bJ6M1_3cm!%IhS74JtL$iPm-A6`PB"
    "+b4w(-~l_=*pKO_IqFE7CMCrqn)G`&KlNwvtM7hR^v-<}P4`cKK!P(Wx15;F7)iG{?5Is4AUg_etEUSKw7oi9&QLbAW65+7<W+)58_>S&1SyD%"
    "p;K~6fkPA1#Z7>Hd(z>dJLjjyca4uce#)U&DYeI6;{-VKV3jyMS}b0Yr)}sTH#W{hDJwguMU3%B)N*fHsH4$_b2IJhP6|I;Or3_)e06O3)6W3p"
    "{{~QNXr*Yg%I-*|Lctlg0}Ko=8P&K-Ex-1Q5rOxgm;DWky=u<`E|d5G9@94g7=1{qAtIi55e1ywZ8qlN;q(X<ysO}W6kiYZY2nF9^$|wOud%Z="
    "s18Et#}vu~VOSx)730PQg(-le&jnE|)Nao*`d;D$%^jP5gnuaS!n&bMppi4q(g02OhnyE(*>gM8sR&0#H3mF3Dh8*`sha(s^I3E?v~^;wgo+nJ"
    "0V4oHZ6LD+t3fdpgI0?xqRcNvn?W*2tNi}@hy)f~bYOkFTVpxw)nY)5min0byU;mx^w+XgVYRt5_rPbS7ND#0{^{6<`Gwox<iZdPVY3mIQYPd`"
    "&C~oZg_=%`#{f20{{A^&?O$x6CQkKZ;FSox?342lI*10tmpl30rw5K?QF<(TK0cM_H1MBM)R!=xV+2tUY%<h|;bOIUM&LY-z|+-j(Pyx7Tt9_b"
    "!A)jhYJS8_D57nw@~lM(w}$vaUFJsEV9Rg_`1_W)hEhw?QmUTZXugkq`V>QjX|la}+5IM*K++Z8+ZERg+jryLLnI}{O0X!gJZSGPCL8!bDat)D"
    "Ui?z6X?FvH+ceBxv$k^=L4vbn3YE5?a~YkCmPkEJyadYCCUY#@bkJ~Z>b84P^~mY#13{2<`S~HkBM&q^L~hj|B>(^b3+^}54q`(X00GLU0g$-@"
    "!2yRavBYQl0ssI200dcD"
)


def main():
    H = Hexagon()
    m = H.m
    n = 2 * m
    N = H.neighbours()
    removed = np.zeros(n, dtype=bool)
    removed[REMOVED] = True
    assert removed.sum() == len(REMOVED) and not removed[:m].any()          # distinct lines
    ends = np.array(NEW, dtype=np.int64)
    partner = np.full(n, -1, dtype=np.int64)
    partner[ends[:, 0]] = ends[:, 1]
    partner[ends[:, 1]] = ends[:, 0]
    lost = np.zeros(n, dtype=np.int64)
    np.add.at(lost, N[removed].ravel(), 1)
    # every point of a deleted line lies on only one of them, and is in exactly one new edge, inside its line
    assert lost.max() == 1 and len(np.unique(ends)) == 2 * len(ends) == lost.sum()
    assert np.array_equal(partner >= 0, lost == 1)
    for a, b in NEW:
        assert np.any(removed[N[a]] & np.isin(N[a], N[b]))

    keep = np.nonzero(~removed)[0]
    nn = len(keep)
    assert nn == n - len(REMOVED)
    newid = np.full(n, -1, dtype=np.int32)
    newid[keep] = np.arange(nn)
    for lo in range(0, nn, 100000):
        old = keep[lo:lo + 100000]
        row = N[old]
        gone = removed[row]
        assert np.array_equal(gone.sum(axis=1), lost[old])
        row[gone] = partner[old][gone.any(axis=1)]
        row = newid[row]
        assert row.min() >= 0
        row.sort(axis=1)
        assert np.all(np.diff(row, axis=1) > 0)
        N[lo:lo + len(row)] = row            # in place: the new number of a vertex is at most its old one
    del partner, lost
    # Delete each center and join pairs in the evolving neighborhood.
    live = np.ones(nn, dtype=bool)
    for center, rank in struct.iter_unpack("<II", lzma.decompress(base64.b85decode(CUTS))):
        assert live[center]
        live[center] = False
        left = sorted(N[center].tolist())
        while left:
            x = left.pop(0)
            rank, j = divmod(rank, len(left))
            y = left.pop(j)
            assert live[x] and live[y] and center in N[x] and center in N[y]
            N[x, N[x] == center] = y
            N[y, N[y] == center] = x
        assert rank == 0
    remap = np.full(nn, -1, dtype=np.int32)
    remap[live] = np.arange(live.sum())
    M = remap[N[:nn][live]]
    M.sort(axis=1)
    assert M.min() >= 0 and np.all(np.diff(M, axis=1) > 0)
    encode_sparse6(sys.stdout.buffer, len(M), M)


if __name__ == "__main__":
    main()
