(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateState.v, SHA-256
   2b184505687e2e2ec436d7f0c544b44df385ffde7ac8dd472b05d72deac1de9c; a table that no file reads is gone. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateState.v, SHA-256
   9301de8cdcff9fca6451fbbb8294b093797ff424f5ef84ced9e0404e2280715c; with the module paths of this target. *)

From Stdlib Require Btauto.
From Stdlib Require Import ZArith List Bool NArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition HEAD : Z := 16180.
Definition FLAGS : Z := 16181.
Definition TIME : Z := 16182.
Definition OS : Z := 16183.
Definition EXLEN : Z := 16184.
Definition EXTRA : Z := 16185.
Definition NAME : Z := 16186.
Definition COMMENT : Z := 16187.
Definition HCRC : Z := 16188.
Definition DICTID : Z := 16189.
Definition DICT : Z := 16190.
Definition TYPE : Z := 16191.
Definition TYPEDO : Z := 16192.
Definition STORED : Z := 16193.
Definition COPY_ : Z := 16194.
Definition COPY : Z := 16195.
Definition TABLE : Z := 16196.
Definition LENLENS : Z := 16197.
Definition CODELENS : Z := 16198.
Definition LEN_ : Z := 16199.
Definition LEN : Z := 16200.
Definition LENEXT : Z := 16201.
Definition DIST : Z := 16202.
Definition DISTEXT : Z := 16203.
Definition MATCH : Z := 16204.
Definition LIT : Z := 16205.
Definition CHECK : Z := 16206.
Definition LENGTH : Z := 16207.
Definition DONE : Z := 16208.
Definition BAD : Z := 16209.
Definition MEM : Z := 16210.
Definition SYNC : Z := 16211.

Definition ENOUGH_LENS : Z := 852.
Definition ENOUGH_DISTS : Z := 592.
Definition MAXBITS : Z := 15.
Inductive codetype : Set := CODES | LENS | DISTS.


Definition code_pack (op bits val : Z) : Z := wrap8 op + 256 * wrap8 bits + 65536 * wrap16 val.
Definition code_op (c : Z) : Z := Z.land c 255.
Definition code_bits (c : Z) : Z := Z.land (Z.shiftr c 8) 255.
Definition code_val (c : Z) : Z := Z.land (Z.shiftr c 16) 65535.

Definition lenfix_l : list Z := [
  1888;5244928;1050624;7538708;2033426;7342080;3147776;12585216;
  657168;6293504;2099200;10488064;2048;8390656;4196352;14682368;
  395024;5769216;1574912;9439488;3868435;7866368;3672064;13633792;
  1115921;6817792;2623488;11536640;526336;8914944;4720640;15730944;
  263952;5507072;1312768;14878741;2819859;7604224;3409920;13109504;
  853777;6555648;2361344;11012352;264192;8652800;4458496;15206656;
  526096;6031360;1837056;9963776;5441300;8128512;3934208;14158080;
  1509138;7079936;2885632;12060928;788480;9177088;4982784;16255232;
  198416;5376000;1181696;10684437;2295571;7473152;3278848;12847360;
  722705;6424576;2230272;10750208;133120;8521728;4327424;14944512;
  460560;5900288;1705984;9701632;4392724;7997440;3803136;13895936;
  1246994;6948864;2754560;11798784;657408;9046016;4851712;15993088;
  329488;5638144;1443840;2112;3344147;7735296;3540992;13371648;
  984849;6686720;2492416;11274496;395264;8783872;4589568;15468800;
  591632;6162432;1968128;10225920;6489876;8259584;4065280;14420224;
  1771282;7211008;3016704;12323072;919552;9308160;5113856;16517376;
  1888;5310464;1116160;8587285;2033426;7407616;3213312;12716288;
  657168;6359040;2164736;10619136;67584;8456192;4261888;14813440;
  395024;5834752;1640448;9570560;3868435;7931904;3737600;13764864;
  1115921;6883328;2689024;11667712;591872;8980480;4786176;15862016;
  263952;5572608;1378304;16910352;2819859;7669760;3475456;13240576;
  853777;6621184;2426880;11143424;329728;8718336;4524032;15337728;
  526096;6096896;1902592;10094848;5441300;8194048;3999744;14289152;
  1509138;7145472;2951168;12192000;854016;9242624;5048320;16386304;
  198416;5441536;1247232;12781589;2295571;7538688;3344384;12978432;
  722705;6490112;2295808;10881280;198656;8587264;4392960;15075584;
  460560;5965824;1771520;9832704;4392724;8062976;3868672;14027008;
  1246994;7014400;2820096;11929856;722944;9111552;4917248;16124160;
  329488;5703680;1509376;2112;3344147;7800832;3606528;13502720;
  984849;6752256;2557952;11405568;460800;8849408;4655104;15599872;
  591632;6227968;2033664;10356992;6489876;8325120;4130816;14551296;
  1771282;7276544;3082240;12454144;985088;9373696;5179392;16648448;
  1888;5244928;1050624;7538708;2033426;7342080;3147776;12650752;
  657168;6293504;2099200;10553600;2048;8390656;4196352;14747904;
  395024;5769216;1574912;9505024;3868435;7866368;3672064;13699328;
  1115921;6817792;2623488;11602176;526336;8914944;4720640;15796480;
  263952;5507072;1312768;14878741;2819859;7604224;3409920;13175040;
  853777;6555648;2361344;11077888;264192;8652800;4458496;15272192;
  526096;6031360;1837056;10029312;5441300;8128512;3934208;14223616;
  1509138;7079936;2885632;12126464;788480;9177088;4982784;16320768;
  198416;5376000;1181696;10684437;2295571;7473152;3278848;12912896;
  722705;6424576;2230272;10815744;133120;8521728;4327424;15010048;
  460560;5900288;1705984;9767168;4392724;7997440;3803136;13961472;
  1246994;6948864;2754560;11864320;657408;9046016;4851712;16058624;
  329488;5638144;1443840;2112;3344147;7735296;3540992;13437184;
  984849;6686720;2492416;11340032;395264;8783872;4589568;15534336;
  591632;6162432;1968128;10291456;6489876;8259584;4065280;14485760;
  1771282;7211008;3016704;12388608;919552;9308160;5113856;16582912;
  1888;5310464;1116160;8587285;2033426;7407616;3213312;12781824;
  657168;6359040;2164736;10684672;67584;8456192;4261888;14878976;
  395024;5834752;1640448;9636096;3868435;7931904;3737600;13830400;
  1115921;6883328;2689024;11733248;591872;8980480;4786176;15927552;
  263952;5572608;1378304;16910352;2819859;7669760;3475456;13306112;
  853777;6621184;2426880;11208960;329728;8718336;4524032;15403264;
  526096;6096896;1902592;10160384;5441300;8194048;3999744;14354688;
  1509138;7145472;2951168;12257536;854016;9242624;5048320;16451840;
  198416;5441536;1247232;12781589;2295571;7538688;3344384;13043968;
  722705;6490112;2295808;10946816;198656;8587264;4392960;15141120;
  460560;5965824;1771520;9898240;4392724;8062976;3868672;14092544;
  1246994;7014400;2820096;11995392;722944;9111552;4917248;16189696;
  329488;5703680;1509376;2112;3344147;7800832;3606528;13568256;
  984849;6752256;2557952;11471104;460800;8849408;4655104;15665408;
  591632;6227968;2033664;10422528;6489876;8325120;4130816;14616832;
  1771282;7276544;3082240;12519680;985088;9373696;5179392;16713984].
Definition lenfix_a : arr := arr_of_list lenfix_l.

Definition distfix_l : list Z := [
  66832;16844055;1115411;268502299;328977;67175705;4261141;1073808669;
  197904;33621272;2163988;536937756;591122;134284570;8455446;1344;
  132368;25232663;1639699;402720027;460049;100730137;6358293;1610679581;
  263440;50398488;3212564;805373212;853266;201393434;12649750;1344].
Definition distfix_a : arr := arr_of_list distfix_l.

Definition order_l : list Z := [
  16;17;18;0;8;7;9;6;10;5;11;4;12;3;13;2;14;1;15].
Definition order_a : arr := arr_of_list order_l.

Inductive codeptr : Set := CDyn (ofs : Z) | CLenfix | CDistfix.


Record inflate_state : Type := mkIS {
  is_mode : Z ;
  is_last : Z ;
  is_wrap : Z ;
  is_havedict : Z ;
  is_flags : Z ;
  is_dmax : Z ;
  is_check : Z ;
  is_total : Z ;
  is_head : Z ;
  is_wbits : Z ;
  is_wsize : Z ;
  is_whave : Z ;
  is_wnext : Z ;
  is_window : arr ;
  is_window_blk : option blk ;
  is_hold : Z ;
  is_bits : Z ;
  is_length : Z ;
  is_offset : Z ;
  is_extra : Z ;
  is_lencode : codeptr ;
  is_distcode : codeptr ;
  is_lenbits : Z ;
  is_distbits : Z ;
  is_ncode : Z ;
  is_nlen : Z ;
  is_ndist : Z ;
  is_have : Z ;
  is_next : Z ;
  is_lens : arr ;
  is_work : arr ;
  is_codes : arr ;
  is_sane : Z ;
  is_back : Z ;
  is_was : Z ;
  is_self_blk : blk
}.


Record icall : Type := mkIC {
  ic_input : arr ;
  ic_next_in : Z ;
  ic_avail_in : Z ;
  ic_outbuf : arr ;
  ic_next_out : Z ;
  ic_avail_out : Z ;
  ic_total_in : Z ;
  ic_total_out : Z ;
  ic_adler : Z ;
  ic_data_type : Z ;
  ic_msg : Z
}.

Definition icset_outbuf (s : icall) (v : arr) : icall :=
  mkIC (ic_input s) (ic_next_in s) (ic_avail_in s) v (ic_next_out s) (ic_avail_out s) (ic_total_in s) (ic_total_out s) (ic_adler s) (ic_data_type s) (ic_msg s).

Record iregs : Type := mkIR {
  ir_next : Z ;
  ir_have : Z ;
  ir_put : Z ;
  ir_left : Z ;
  ir_hold : Z ;
  ir_bits : Z ;
  ir_in : Z ;
  ir_out : Z ;
  ir_ret : Z
}.

Record iw : Type := mkW { w_s : inflate_state; w_c : icall; w_r : iregs }.


Inductive ares (A : Type) : Type :=
  | ARun (a : A) (w : iw)
  | ALeave (w : iw)
  | ARet (rc : Z) (w : iw).
Arguments ARun {A} _ _.
Arguments ALeave {A} _.
Arguments ARet {A} _ _.

Definition AM (A : Type) : Type := iw -> ares A.

Definition abind {A B} (m : AM A) (f : A -> AM B) : AM B :=
  fun w => match m w with
           | ARun a w' => f a w'
           | ALeave w' => ALeave w'
           | ARet rc w' => ARet rc w'
           end.

Declare Scope am_scope.
Delimit Scope am_scope with am.
Notation "'do' x <- m ; k" := (abind m (fun x => k))
  (at level 200, x name, m at level 100, k at level 200) : am_scope.
Notation "'let*' x ':=' m 'in' k" := (abind m (fun x => k))
  (at level 200, x pattern, m at level 100, k at level 200) : am_scope.
Notation "m ;; k" := (abind m (fun _ => k))
  (at level 100, right associativity) : am_scope.

Definition gc {A} (f : icall -> A) : AM A := fun w => ARun (f (w_c w)) w.
Definition gr {A} (f : iregs -> A) : AM A := fun w => ARun (f (w_r w)) w.


