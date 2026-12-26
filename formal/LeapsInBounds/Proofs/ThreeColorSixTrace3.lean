module
public import LeapsInBounds.Proofs.ThreeColorSixRead
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem p3 : Good [0, 0, 1, 0, 1, 1] :=
  sound (tree% 0 "k0") _ (by decide +kernel)
public theorem p9 : Good [0, 0, 1, 0, 2, 0] :=
  sound (tree% 1375 "g0") _ (by decide +kernel)
public theorem p15 : Good [0, 0, 1, 0, 2, 2, 2] :=
  sound (tree% 2235 "0H0H6060;[dHab:=F||BS5||BS5;[dHab:=F`b:=F||BS5;[dHQH`^9<^0X62PZ0X62PZ0X6R1[H`2S;0ZQ0X:0ZQ0X:0ZQ1PI0H0609;?N||BS5||BS5;?N||BS5||BS5;?N||BS5R1kVP28EX0BS7:PDQH`:6|P3XEh0JS7>PFQ1PI0H060Y1@bb:=F`b:=F||BS5;[dH1;[dHab:=F||BS5R1kVP28EX0B5:PDQH`:6|@5ED160V1P1608|ldabC7;?M`b:=F||BS5;[dH1<NQ>HEh3JeV`h5jPEQ?XE0SGH?J5E`hC7fSfdAC7<NQmXEDQ1PI0HP10R1@bbC7;?M`b:=F|lhab:=FPI@BS7EK2EdhA5PNJEdhA5ddAC7=M@5=NDQ1PI0HP10R1@J0T|ld1;[dHab:=F||BS5H6TV19EK2EDA5@5ED1=MddAC7DA5EP1PI0HP10J0P`b:=F||BS5;[dHQI0^9<^276jPEA5`h5ED1SGDA5<NA5EH0H606H0P608609;?N||BS5V1hV@5=ND1V19=ND1EdhA5DAS7EH0H606H0P60860Y1@bb:=flH6PK2EDA=?H6TV19E@5ED1EDA=?R1gFP1PI0HH0LH0PK2S_LdbA;7V17<NA5E`h5EDQ1PI0HH0LH0PKR1@B;7]LH6LH6TdhA5DAS7EH0H60660760hVH0T609]llH6LH6TV19E@5EDcSH`96LP1PI0HH0L60760X102SGDA560V1PQ1`I0LH0P608609=NDQ1PI0HH0L60760X10R1@J0TD[3") _ (by decide +kernel)
public theorem p21 : Good [0, 0, 2, 1, 0] :=
  sound (tree% 4705 "j72") _ (by decide +kernel)
public theorem p27 : Good [0, 1, 0] :=
  sound (tree% 5699 "R71") _ (by decide +kernel)
end LeapsInBounds.Proofs.ThreeColorFlag.Six
