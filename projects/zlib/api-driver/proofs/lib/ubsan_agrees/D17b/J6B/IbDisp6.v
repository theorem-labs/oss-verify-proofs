(* E24b, IbDisp6 (       ): the mode dispatch at 0x148 (        ): s2 = 0, a1 = mode - 16191 (the bias at 104(sp)),
   s7 = -2; in range the jump table at lenfix+0x71a (96(sp); word offsets from its base, read-only data) sends each of the
   walk's six modes to its arm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Tab7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbDisp6 () := KReplay.lz_vm "##v/I47Corelib7Numbers7BinNums1Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sp=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!up,4Init9Datatypes6option!sH45Logic2or!s@;eq00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState4TYPE!s|t6STORED!s~t5TABL!t}u3LEN!vxuDON!tyvBADC8!s{VPropExec4getrK!z~D!|;>1Z!|4/!z`-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!|483and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!u,Z6MemRel4cell!y#W4D17b3D6U6Segs6u8s6u_segs!t{=addK!#4/:3nat!x04!sE2!u~>opp!u;]J6B8IbA_Tab79cell_neg8!tZ<4list01I4!t[&9micromega:ZM!s1';!tp%!tV$!#6v=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!t8F7!vY<8B!u#&C!yJ@CZ!sT$Checker_soundK!#<d:1!wP=bool00K!sFA1!tZA=!tZ0C!z@<4find!}N=sub!#BL=N00!#7>@;bv_unsigned!sPA5bv_eqC!vL76eq_!zx5!vh'x00I!#:YU6CatSim6msteps00!#;E`mkst!#7'f7s6u_rom!#8bY9!#:i$Tac6reg_in!#5ZA2!yzB2!wV88!wV%_r!sd,5Lists7ListDef6Forall02I!#:yY!u=%8sidecond00C!sobc_denot!vud3mkEC!#;&;app!x#eNoVals!snd2F0!udeF0'K!x1j5K!#B|c4expr02!sok1!#BW`<cell_read_at!#6?;6modulo!#6_<mul!sc=of_nat!#4I_3rdn!#G?ee!#D$<!#Q1&1!#T#:?!s<26BvBase=bytes_le_to_Z!#3RB1!~aa9scs!~bj=!t`%_of_rev!#=v73and!#=w3!#L=-!}Re7pins_ok!#?+<prod00I!|<j!#?u=!t7$!#IR<2le!#GE?2!#E%E8!#CDD!smG3!{'D2!#EDH3!|afvv!xsd8vb_goals!xt<3nat!z+f8f!t7&!zverg!sp$!#>Y`6region00K!smh!#J;E3!#4-`7flat_ok!#>{<snd!t1a6sok!t0@fs!#5Sd8!x,&!xwe;symex!#M;$C;!ssU!#UQ'7IbDisp63FXG6ibD1_C!tkd4RVal!yra9sym_state01!{Sbsentry!#7r[!t_5!#Gva3run!xne!uK$!t_%!zr<6length!}2bregs_ok!|mc_reg!#5Wechanged!soesr_pins!uMa5sr_i!#4$binv!v~d4s_pc!sia9mem!#Ck_!v2+_log!#ZX9x01!#Rt;tra!wVc6sr_get!#d;_6IbCtx68pcb_disp".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** the jump table: 19 targets (every index but the six modes' goes to inf_leave) *)
Definition IB_JTAB : Z := AddrU.a_inflateBack_1.
Definition ibjt_pcs : list Z :=
  [pcb_arm TYPE; pcb_leave; pcb_arm STORED; pcb_leave; pcb_leave; pcb_arm TABLE; pcb_leave; pcb_leave; pcb_leave;
   pcb_arm LEN; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_arm DONE;
   pcb_arm BAD].
Definition ibjt_off (k : Z) : Z := nth (Z.to_nat k) ibjt_pcs 0 - IB_JTAB.

Lemma ibjt_chk : chk_rom s6u_segs IB_JTAB (ctab_byte ibjt_off) (4 * 19) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ibjt_cells : forall mem, rod6_clear mem -> cells s6u_segs mem IB_JTAB 4 4 19 ibjt_off.
Proof.
  intros mem HM. apply (rom_code_cells s6u_segs IB_JTAB ibjt_off 19 mem ibjt_chk); [| unfold IB_JTAB; lia | unfold IB_JTAB; lia].
  intros x Hx. apply HM. unfold IB_JTAB, ROD6_LO, ROD6_HI in *. lia.
Qed.

Lemma ibjt_read : forall mem (a : Z) k e,
  rod6_clear mem -> 0 <= k < 19 -> a = IB_JTAB + 4 * k -> e = ibjt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, rdn s6u_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (ibjt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Definition ibD_C : cfg :=
  CFG [] [] [] [pcb_arm TYPE; pcb_arm STORED; pcb_arm TABLE; pcb_arm LEN; pcb_arm DONE; pcb_arm BAD] [].

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, rdn s6u_segs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IB_JTAB) / 4) in
      apply (ibjt_read m a k e Hrod); [lia | unfold IB_JTAB; lia | vm_compute; reflexivity | lia]
  | |- exists bs, rdn s6u_segs _ _ 8 = Some bs /\ _ => fail
  | |- @ex _ _ => fail
  | |- _ => first [ lia | sep_solve ]
  end.

(* the bias add (a1 = mode + 2^64 - 16191) is cut off from the table read: symex keeps literals unwrapped, so the index
   is restated mod 2^64 (zw) between the two runs *)
Definition ibD1_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x144))] [].

(** s2 = 0; a1 = mode - 16191 (the bias at 104(sp)) *)
Lemma ib_disp_a : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  getr R 2 = zw FR -> getr R 11 = zw m -> 0 < FR < 2 ^ 63 -> cell s6u_segs M (FR + 104) 8 (- TYPE) ->
  exists R', msteps s6u_segs (mkst R (zw pcb_disp) M s6u_rom)
                    (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom)
    /\ getr R' 11 = zw (m - TYPE) /\ getr R' 18 = zw 0
    /\ (forall q, reg_in q [11; 12; 18]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbDisp6 ()) [] "#'Iyp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000Ng001:S11g001XS12g002=S13g002bS14O1O1S15O1S16g003GS17Q11Q13!s%4!sR&8O1S19O1!s4%:O1S1;O1S1<O2S1=Q1<g003jS1>Q!sp&!sR$S1?O1pB1000Q!ti$4LS1@g004fS1AQ10f3g005@S1BO3Q1@Q!s;,6VS1C!s;37nS1D!s;39ES1E!s;3:ZS1FO3!s8-<0S1GO3O2!s$'!sB$<g00=ES1H!sJ$>GS1IQ!v2$>jS1J!ux/Kg00?HS1Lg00?dS1MQ16Q1KO2dO3O2g00@GS1Nf1O1!tE&<Q1Hf4Q!sw$Q1JQ12Q15!sr%OQ1LQ!sh&O!sh$S1PO2Q1Nf5O1O3g00ALS1Qg00AgS1Rg00BCS1Sf3O2Q1R!tz$BaS1TQ1K!t%'!s%/!u%&U!wv'VO1O2S1WO2!tx$C>S1Xg00DAS1Yf5g00ENS1Zf4Q!ui&!s%%2!s+'!su&[!su%!s3%\!sp$EkS1]Q!s%7g00FJS1^!sT%_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eg00FiQ1BO1O5g00GFf6Q1Zf5Q1\O2S1fQ1Bf0g00HVS1gg00I6S1hO1g00IbS1iQ!s3&JBQ10!s0%`S1j!s3'K>S1kg00KbS1l!s;'LMS1mg00LlS1nQ1ng00MLS1og00MlS1pQ!sQ&Q1mQ!sG$Q!sB$NPS1q!{2%O;S1rQ10Q1SO2S1sg00O^S1tQ!s<&!w]52!vx'V!vh,!vp,uO2S1vO4g00PES1wO7Q!tU9Q!tP$Q1vQ1tg00PeS1x!s7$!tF%KO2S1yQ1;O3S1zO4Q1wO7O7g00QH!su,oO2S1{g00Qjf0f2g00R\S1|g00S6S1}g00SVS1~O2S20!{5$}g00T6f0f!|I$~O3dg00Tb!uw%f1O3O4S21i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1QQ1RQ1SQ1u!{A$Q1uQ!{=,:!zv$2!}e$f0i237__arith!sd$3!sd-B!sd&BQ!sT%eO5Q1XQ1Yf6Q1fQ!yy$UAS23Q22!sT$S24!z&$U^S25Q17f!v4$7f1O1!s}$AQ17f2O1f1f0!#3N&g00V<S26f3!u{$!s/$1O2O3S27!#5<&AQ10Q26f2f1!sI%2f0O2!sh&7f3O1!sA$3!sV%S28Q27!sB&4O1!t$$!sB&g00Vff2!tO%f0n20010!s#$12!s-%0i242b2pB0124i252b1!s2$5i261n!s1$6S29Q!uW428pB1124!s+$5!s+$6S2:f0Q1;Q1I!s+$J!#8\63!{'-!{:/2Q18O1S2;O1S2<!{D62=!s3/>Q1LO3S2?Q1NQ2>O1S2@Q1|!vY$>!#7@%0Q26Q1;Q2?!vf$!s1$@O2O3dO4i271H!xr$7S2A!#6l&!u-$!t&$Q1M!s2%O2dO3Q2@O3S2Bg00WJS2CQ1<Q2?!#8J$WfS2DQ1=!s%$Qg00X@S2EQ1Yg00YDS2Fp,2fxf;f1f:g00ZFS2GO5Q!s>'0Q1N!vI-!v-$!ua1HO1S2If:Q2GO5O3!yr'<Q1Hf0!#8k&O!v-&JO2S2K!v3$3f<!zf$!#9E$!s[7JQ2<O1S2L!sc&MO2!t\$SO1O3S2NQ17Q16O1S2O!}w+[RS2Pf0g00\ZS2QQ2OQ2JQ!s/%!#:G+3Q!#8:$S2R!t&$!sG&2MQ1gQ2OO1S2SO3!s$$2g00]:S2TO3S2U!tt,!{e$S2VQ1Hf=!|3%!{<%i281q!z0$8!#<u$i292R'!zk$9O2i2:1b!s3$:Q29Q!zR12H!ua&WQ2I!yF'H!yF3W!yF,I!yF&!yA'X!yA1H!yA-H!yA&IO3S2YQ!y<&W!s+$!y7,Q!y2$!xm+<Q2?f;!xI$S2Z!y+,f1!s<&!x&/!xG+=!xG02N!vz$!vZ'!vQ%>!vQ/!vL,S2[O2!vI'!vD&!#A,';Q!#A|0;Q!#Aw0;Q!#Ar0;Q!#Am0;Q!#Ah,;Q!#Ac-!uy7!ue-Q2W!uf,!tq/f!#51$0!{2%3g00]ZS2\Q10Q1B!s+$!yF'=Q2J!#A7$0!v7$!w:=?Q2?f>Q!}=22W!s:&!w882!w8+S2]!w;<A!w;9!uE,i2;3H11!sA$;i2<1m!s@$<!u=,<!u='!#@[$3g00^8S2^g00^YS2_g00_bS2`Q1Yf<g00`iS2af=g00anS2b!{+$Q!wF&gQ10!sj&bKS2c!s0$cSS2dg00dWS2eO4S2fO3S2gg00e\g00feS2hQ!#Bq9!s%UeO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32Q1\!#=O$gnS33!#B/&!#:,4!s;53!#BY6!s%~!s%:!#Cm5!s$~!s$+S34O1S35O4S36Q1gQ2_O1g00i7S37!z8$Q1Zf;Q1\O2Q1eQ24Q34f5!#6O$g00jBQ24!#Bd$g00jb!w@$9!si$k?!y'$!~v'S38O8!}b$iQ1?O1S39Q39!}7'>Q39O1S3:g00k_S3;Q1Yf=!|'$Zg00l`S3<Q2af>Q!{`/<!{`,Q2cO3Q2dQ!{Q$3=Q32O2!u,$O1Q1eO4g00meQ39f0O2S3>!#C-,nGS3?f0O1Q3<Q3=Q35O2O3O2i2=2bs!}m$=O2eQ!}A&Q2fQ36O4eg00oDS3@Q2_Q2gO2O6g00oeS3A!sN+2QQ2_Q!vx,O3S3BO4S3CeQ3Cg010mS3D!sg$!t'$=Q3=O3Q3Bf0O4Q!so%=!tb$!s\$EeQ3Eg012<S3F!#3P+?!#<~&K!#;:$3GO2S3HQ1Nf=!#>R3?Q2JO2S3I!#4$+S3Jg012WS3KO2f;Q3FQ3JQ3Kf2Q1LO4O4!sg,!s|$Q!wR%?!wR0=!wR<L!wR$!tW1!tM%3<Q3LQ33!tV%!sI%3K!yD%MeQ3Meg0133S3NQ3Lf?Q2Qg014<S3O!x$$14\S3PO2S3Qg015eS3RQ10Q3PQ1KQ32O4S3SQ2QQ3QQ!s@,O!t>+4Q1gQ3QO1S3TO3O3S3UO3S3VeQ3VQ3FQ1Qg016ES3WQ1Sf>O2S3XQ1Rf>Q1WO2S3YO2Q3K!vL$XQ3Yp-0Q10!u|$hO1Q!#Py'16aQ10f1O2S3ZQ!#Py'17?S3[!#Nr8k!s=9!#OH?sQ1tg017c!s4$4O2S3\!#O7%g018F!sb7f3O6S3]O7S3^g018jS3_Q1nO1!t:Cg019LS3`Q!t2+O8Q1{Q21!#O3$!#O#$!#Nv$i2>4__x!#K5$>i2?4__p!s4%?S3a!vU'!#N]%f0O!#D>$3bQ!w?%1O2!#<U,>!s+$?S3cf0Q1Rf?!wS$f?f;O3!#OP$!wN9Q!wB,Q!w=Q3]!v+A3\Q1tQ!#S]%yQ11!#7s$3!v7&S3dO7S3eQ!vy'3d!vJ=!vB%!v:'f!v:+f1Q1Rf0!ub$O2S3gQ1Rf1!s5$!v:7h!v:$Q1Sf?!v:1O4!~0$!w4$Q!v~%g01:3S3iQ2af@!~00>!~0<jQ3!wi$k!#SP$3k!tg&!}s$S3leQ3leg01;8S3mQ3j!};$Og01<BS3nQ10O2S3oQ3RQ!s4$Q3!uA$!}F%oO1S3pO3S3qO2S3reQ3rQ1LQ3KeQ3KeS3sg01<aS3tQ2afA!u$0?!u$<uQ3pO2S3veQ3vQ3Fg01=kS3wQ1YfAQ2afB!so0@!so<xQ3Rg01?4S3yQ1}g01@;Q!#?f%!#Re1U!#<U-zO3S3{Q2TO4S3|O4S3}!#3C&WQ1SQ1Zf@!#:M$2!s8$Zf@Q3zO2Q22O2!{9\3^Q!~0JQ3`g01ABS3~!{;'!#[i$\O2!{2+!zwJ40!u#&!}z'Q1Zf1!uT&!zn641!~&%A!~&%Af=O3S42!~,b!}%-!}vA!ug13zO2O3Q3`Q!#^O+!umJ!tz'3g!x1&1!x1-!um64!}]+A!um,5!}`,Q!v\+Q3<Q3xQ32O2S46!#cq$47!yA'Q46!t7,O2eg01AeS48!sY${O2eQ1}p-0g01BkQ!zu$Q3|O3S49g01CHS4:!{m%3xg01DM!sI0;O4Q!sp%4;O2n!#\E&20101eQ3}eQ1LO4g01DjS4<!sn'!~O%!so%O2S4=Q3|Q1gQ4=O1O3S4>O4S4?eQ4?g01F4S4@p,2fxQ1Yg01GAS4AQ2j!xb$}O1!}J$>Q3PO1g01HQQ35O1!sC$!s;%!sy%BQ3UQ3qQ4>fC!}|&A!}|,S4CQ2c!}}%Q2>Q2@fBQ2Gg01IWS4DQ33Q2HO1S4E!u1$PQ2hQ1^!tJ%!s4&]Q!#hp%4F!s<&32!sE-`O1S4G!s7-aO1S4H!s7-bO1S4I!s7-cO1S4J!s7-dO1S4K!s7-eO1S4L!s7,2iO1S4M!s7-jO1S4N!t_'3!#_r<!s%~!s%a:O1!s$~!s$0S4OO1S4PO1S4QO1S4RO1S4S!sA%T!x\+35!w#-m!xs/2n!s40o!s40p!s40q!su,3Q1S!sB0s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/30!|v%!|s$3!s$IS4U!sA=VQ1gg01JaS4WO1Q1]Q3!wA$X!tB$!#>O1JQ!w`$4!sB31^Q4T!s=6!}V%!sB9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=82i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=%3p!|E;!s$MS4Y!t,$yQ3{!}n$y!#;A$Z!s3$O!s?$yO2O1S4[!sF'!sW$O!s%'P!#Hj$4\Q3nO2S4]Q3PO2S4^Q3RQ!s4$!s/$\Q3n!u9$P!u9$2Q1\O4Q1eO4Q35!#I>$4^!tJ%_O9S4`Q3BQ1|!#Iz$KhS4aQ1i!#X_$2S4b!sz$!s9+Q!sU$O4S4c!#ku$4bg01M2S4dQ1YQ!#>Y%~!#>\'4Bg01N4S4eQ2>!#>C$g01OAS4fQ10Q4CO2Q4>O5Q!#Yz&8Q4cO3dQ20Q1|Q1<Q2@O2S4gf4f3!#vB%L!#g{-g01OaS4hQ2afD!#JE/B!#JE:4ig01PgS4jQ4`O1S4k!#xh$!#pK$AQ1}Q!#pj$1QlS4lg01S5S4mQ3Ug01T>S4nO2Q4k!#jn$TO3S4o!#hM/F!#yB%4p!#p8&@1rpB112@!u#%UBS4qQ1YfCQ4iQ4`O4!#j91DQ2@fCQ!#tP43<Q!u4$VGS4r!u4&sO2O1g01WJS4tQ4ifCg01XRS4u!sG&vO3!#jp%!#`{$i2A1RpB012A!#m$1!ve%E!ve0C!#C--w!vh2xQ!v[0!v#2G!v#'y!#H/,@!t7$!uu$DQ4x!uu7EQ2@fD!uu:xQ!uh%Q4tQ4xfDQ!uV4!uQ%!#n8=FQ2?fE!#n85E!#n8;Q1B!#n9%S4zO3S4{!#n<;H!ul'|!#n?<f0!w80G!w80E!w8/}!w82~!w8@I!tJ&50!w89FQ4~!w87GQ2@fF!#uV$51!w;5~!w;/~fF!w;5!uC,H!uC0F!}<;52Q4kf1!u@51H!$&l$S53Q1HfJ!s2%4!#r-/!uI-GQ52!uI7HQ2@fG!uI&!xV,1!uI&52!uI-52fG!uI3!yV>JQ2?fI!yV6!s:%O3S56!to$!y;=L!uL%7O3S58!y>1S59!yA2!vv%J!vv0H!vv<:Q4kf3!vv86!tD%;Q1HfM!s2%<!vv;JQ2afK!tB0I!zW-5=!tE2>!wK7KQ2@fJ!wK&?!s=+4!wK'>!wK/>fJ!wK4!u:57!u-%@Q1HfN!s2%A!u:;KQ2afL!u:0J!vV<B!u77LQ2@fK!u7&C!s=+5!u7'B!u7/BfK!u71!yZ>NQ2?fM!yZ6M!yZ+D!yZBP!ut%E!#{02S5F!yW2!va29!s_%GQ!sb2!vX-NQ2afO!vX0M!vX<H!vX7OQ2@fN!vX&I!s=+8!vX'H!vX/HfN!vX2!tX+OQ2afP!tX0N!tX<J!tX7PQ2@fO!tX&K!s=+9!tX'J!tX/JfO!tX/!x0>RQ2?fQ!x06Q!x0+L!x0BT!wO%M!x05N!~a3!v&$QQ2afR!v&0P!v&<O!v&7SQ2@fR!v&&P!s=+<!#s?+S!t,0Q!t,<Q!vT/QfR!vT1!tC0TQ2@fS!tC&R!s=+=Q2I!s=&O3S5Sf0i2B1x!ul$B!si&!sU0!tr+T!tr0R!tr<TQ4E!tr+TfSQ1gQ4W!sO%!tw7UQ2@fT!tw&U!s=+>Q2I!s=&!wp'ef0O1Q5SQ2AQ2BQ2\!#F%$!s+$!sy0Wf0fV!y;1@Q2I!s:&O3!ud$:f1Q2?f0O6!sd2VQ2?fU!t_&V!s=+?Q2I!s=&O3Q2XQ2Y!tQ'I!tQ5YQ2?fX!sk&W!s=+Bf0!s<&!tT/W!tT6XQ2?fW!sg&X!s=+AQ2W!s=&O3g01YVS5Y!|<;ZQ2?fY!sj&!$391Y!xr+[!|?B\f!$1P5S5\!|<,fBQ3F!yS'!uc-Q2W!ud+Q!#|a-B!#|a$5]Q4zO3S5^!sD3!$<=05_!te01HfD!}{%`Q1Hf[!tn5S5aO2S5b!}}$3FQ5^Q5bg01Z0S5c!t4+1PQ2OeS5dO2S5e!{P,Y!{P0W!{P<fg01ZNS5gQ4VQ5dO2!$&9$NQ4TO1S5hf>Q5dO1S5i!#Mm%5hO2O6!u<&5eQ5hO3!yZ&5h!te$AQ1<f0!v4$!y5%!$<v-5hQ4z!$<h%1S!$<h15h!$<h'4z!$<h/Q1HfC!w7&jf0O6i2C1A!sB$C!v;$_Q5aQ!v6/IQ16Q2L!$S-+2L!$S-$5k!vP%lO2S5m!#7r&fQ!uy&l!uy,1SO1f>Q5lO1S5n!uv&!x@'2S5o!u~,m!xX/p!v-&!s9&!v3/!sL+!v8&5o!uP&MO2f0O6S5q!uK%f:O4!s$%i2D3Hms!s=$D!v+%!s2/i2E4__rc!s4$E!s}$Di2F4Hinv!s4$Ff1f0O2n211100001012!#l^%!sF$7i2G3Hfr!s3$G!sSEH2H!#Ok$H!sRC!|g&!sL&0!sL-12B000i2I1e!u-$Ii2J4Hsok!s4$Ji2K3Hfb!s3$Ki2L3Hv!s3%Li2M5Hpin!v,%Mi2N4Hsc!#qt$Ni2O3Hs!v$%O!tK$;f=f0f7O!tY%!$L0%!$@=&<!$@m1<!$@m1<!$@m1<!$@m-<!$@m0!sK+=!s{2=!s{2=!s{2=!s{/=!s{-!#?#=>Q2?f=!#8j00Q2W!s:&!#Q=6f?!$DaD@f!$@LAf!$QT%f>!u[%!$Bf%C!s+$!so$3I!$B_FAQ2?f@!u66@!u6-!$BE=C!twC!s:$;!s4$!$B9,>!$B9+C!tp%^!$6b+>Q3LO3S5r!$7>,Q!$;3$>Q1Zf=!$;317Q!$:X&!$:P-3:Q!$:C$?!t5$!#x0$j!$9l3Q!$9`+Q!$9[,j!$9['!u1$!$9U,>Q3L!$9U$Q!$9P$5rO2O6!$8Z%!sD%BO4S5seQ5sQ!$93-?Q3j!$932?!t:$!sW$teQ5tQ!$9--AQ3GO2S5uQ1Nf?!yH'!sE-!#7+$v!vg,S5wQ3KO2f=Q3FQ!s3$!$8s5!sw$!u^$u!$8I5!sv%!sD&3!t#%!$8I/5xeQ5xeQ3NQ3ufAQ2!$7h$!$7q:CO1O4Q!$7i%5yO3S5zeQ5z!$7i$!$3K%@O2S5{Q1Rf@!$7d$5|!$7d'5{Q5|Q3aQ3cQ!$$D&Q3fQ3hQ!#}d-!$0F1Q3iQ3x!$/o$5}!$/o$5}!$/o/5~eQ5~eQ3m!sP$qO2S60eQ60Q3sQ!$-~$C!#=S%4C!#=D061!$-o$62eQ62Q3FQ!$-j$CQ4iQ3|O4S63!$,V2B!$,V0B!$#:+Q40Q!$''&C!$''$Cf?O3S6!#<c$3Q43Q!$$],C!sG,!$$];4i!$$]$6!$$]%6!$$]+6!$$]0Q48!sT$!$$X+Q49Q!$$C$!#ce$!$$3%!s1%!$$3363!$$3$Q!$$-$!sY%>O4S68eQ68Q!$#c+Q!$#^04BQ5y!$#:%EQ4w!$#$2DQ2GQ4DQ!#~s9!#~f4!#~^'!#~V'!#~N'!#~F'!#~>'!#~6'!#~-'!#}~52Q4R!#zz%69O1Q!#v|=6:!#Kb&Q4XQ4YQ4ZQ!#lv,4_O9S6;!#kp%!#k[3!s@$O4S6<!#k[&Q!#kV;Q!#kQ$!vZ&!#kL$w!#kL46<!#kL%!#kA<!#]-%F!#Ey/D!#Ey:6=Q4jQ6;O1S6>!#k77Q4lQ4mQ5yQ4nO2Q6>O!#k$'6?Q!#d}/!#WP,EQ6=Q6;!#RH3FQ2@!#fc4!#4K$6=Q4r!tZ&@!#P/&6=fEQ4u!s=&AO!#g{6!#jN44~Q!uE06?Q!#eS?!tx-!#e?8!t_,4~fFQ!tW:!#=,=HQ2?!#d#%!#=,0G!#?=;Q1C!#iT&6BO3S6CQ!#=K754O3S6D!#iNKI!y10G!#au,6E!y42F!ve4!#>i-K!#iN%6G!vy9HQ6F!xs7IQ2@fH!#Q+$6H!xv5F!w5-6FfH!w55!uC&5:Q6>!#h|,!tn+53Q57!#_+:I!s^$!te5JQ2@!#gS%S6!#^Z+!#hj':!te-5:fI!te3!xl>LQ2?!#c7%!xl1K!#Sk&6JQ1QQ!xQ<AO3S6K!#Sh16LO!#ha35BQ6>!#h7,!v1,;Q1HfOf1O2S6M!v:;LQ2afM!y70K!#3B;N!vd7MQ2@fL!vd&O!s=+!#h'&6N!xK/NfL!vd4!u-3@!#d?=MQ2afN!t}0L!t}<P!t}7NQ2@!#f\%S6Q!s=+!#gq&6P!t}/PfM!t}1!xa>PQ2?!#cf%!xa1O!xa+R!xa?1HfR!ws%S!#YQ36TO!#gq3!vO,GQ!sY2!vO-PQ2afQ!vO0O!vO<U!vO7QQ2@fP!vO&!#^;+!#gh&6U!vO/UfP!vO2!tX+QQ5O!t-7RQ2@!#f'%S6!#[q+!#g>'O!}</OfQ!t-/!wU>TQ2?!#c]%!wU1!#cq'6X!wUBV!wU%Y!wU5ZO!#g>6SQ5T!#9P/!#cB+!#fX,U!wS0S!wS<[!vv/[fT!un1!ub0VQ2@!#b~&6\!s=+=!#b~-S6]f!#VH$!#fS&!sP0!tm+V!tm0T!tm<^!#fS,6^fU!#fSBWQ2@!#eE%S6_!s=+>!#e\01!#fS'6]!#fSCY!#di'!s9+@Q2I!#d}5!#fS-!#di,?Q2I!#di'!#f?C[Q2?fZ!u8&`!s=+Bf0!s<&!#f?:!#e?,A!#e?-Q!#e~<\Q2?f[!t:&a!{#1[!se'!z|A^!#U-@!#ex-!uD/Q2W!uE+Q!#P_+]Q!#?y$bQ1QQ!#eT1!#eK$]!#eK56cO2S6d!#eK&6bQ6d!#b6%!#e5-[!z20Y!z2<eQ5gQ6:!#e0/69O1S6fQ!#e%'6f!#e%06fO!#e%&6fQ!#at,6B!#e%66fQ6B!#e%&K!#e%16f!#e%'6B!#e%0!#dw$!s3$!#dr&6c!ub'!#dG&!u8,!#dG1Q5nQ5oO6Q5pQ!#c;4!s6$!#c45!s+$!#c+%!s+$F!#a{GG!sLH!#boc!tl$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!#b<&?f0f9!#b<8>!#a/1>!#a/1>!#a/->!#a/-!sI+?!si2?!si2?!si/?!si+!#9Y=@Q2?f?!#4/0!}X$?!|N4!#ap'A!#apDB!#apK@!uI%!#ap%D!#ap+5v!#apFCQ2?fB!u66B!u6-!#ap=E!#apX@!#ap+D!#ap3@Q3uO3S6g!#ap4@Q1Zf?!#ap19!#ap@AQ1NQ47!#a`@x!#a`;@Q3u!#a`/6g!#a`,!sD%BO4S6heQ6h!#a`/AQ3x!#a`2A!t:$!sW$ieQ6i!#a`/C!#a`$6jQ1NfA!#`^1j!vM,S6k!#aV$?Q3FQ!s3$!#aV5!sm$Q3<Q61!#aV6!sD/3!t#%!#aV/6leQ6leQ3NQ61!$[3$!#aV>D!#aV-6mO3S6neQ6n!#aV/BO2S6oQ1RfB!#aV$6p!#aV'6oQ6p!#aV%!#^o'!#aV$6!#aV@4i!#aV$6q!#aV$6q!#aV/6reQ6reQ3m!sP$qO2S6seQ6s!#aV%4x!#a;%teQ6t!#a;+EQ6=!#a;%u!#a;2D!#a;0D!#a;8E!#a;$EfAO3S6v!uJ&!#a;0E!sG,w!u\,!#a;06!$|V$S6x!#a;%y!#a;+x!#a;36=!#a;8!uF$!#a;&!s1%!#a;4u!#a;/!sY%>O4S6zeQ6z!#a;?6m!#a;%GQ4}!#a;2F!#a;~!#a;E!%@c&4Q!$]<'6{!#a@A|!#a@E}!#a@;}!~E&~!#a@K!v_&!#a@$}!#a@5~!#a@G52Q4jQ6}O1S70!#`n>6m!#`n$70O!#`n'71Q!#\E/!$B~26}!#LJ+!#`]452Q4r!tI&2!#Np'2fGQ4u!s=&3O!#`]H6FQ!u4071Q!#\b@!tg,!#\N8!t_,6FfHQ!tW:!tU0!$D'$!#=U0Q1D!#`0&74O3S75Q!$Cm3!wQ,>!u;4!#<+'5<O3S76!uI9JQ5>!w20?!w25>!uI-5>fJ!uI5!tT'BQ70!#^q,!tT+53Q!$BQ>5B!tQ0!$Ak+!#^]'B!tQ/BfK!tQ3!vl1DQ1QQ75Q!$@d34hQ6PQ70!#]Z,!tr,;Q1HfQf1O2S7!#`n;NQ5H!t{0!#`Z+!$Ey'H!t{/HfN!t{4!tH3@!#YK=OQ5J!t?0!$?u+!$E%'J!t?/JfO!t?1!v:1L!v:'!$>n2!t`0GQ5!#`U;RQ5Q!t`0!$>S+!$C1'Q!t`/QfR!t`2!sr+!#Wm$!sr-!$=S+!#Z3'T!sr/TfS!sr/!#EH5!$;;,0Q2W!#W;+78!uq&!#E::X!xj%9!#Yz37:O!#Yz6UQ6^!~m0!#Vi+!#Yz,W!#Q#/U!#Q#:7;!u]-7;fV!u]1!#Gs/XQ2@!$<L&7<!s=+=!#Va-S7=!#Yz1!sP0!tm+X!tm0V!tm<>!#Yz,7>!$9N$!#Yz>YQ2@!$?%&7!#3[+>!#Y'01!#Yz'7=!#YzC[!#XL'!s9+@Q2I!#X`5?!#X`8?Q2I!#X`+!#YzB]Q2?f\!u8&@!s=+Bf0!s<&!#Yz:!#Y;,A!#Y;/!#Yz<^Q2?f]!t:&A!{#1]!se'!z|A`!#YzL!uD/Q2W!uE+Q!#Yz-!#9k$BQ!#Yz:_!#Yz57CO2S7D!#Yz&7BQ7D!#Yz5]!z20[!z2<EQ5gQ6|!#Yz0{O1S7F!#Yz+7F!#Yz07FO!#Yz&7FQ!#Yz,74!#Yz67FQ74!#Yz&J!%k,$!#Z#07F!#Z#'74!#Z#C7C!#Z#2!u=,!#Z#~!#Z#~!#Z#~Af0f;!#Z#8@!#Y+1@!#Y+-@!#Y++!sG+A!sW2A!sW/A!sW&!#WK=BQ2?fA!#3h0!}9$A!|/4!#Y['C!#Y[A5`!#YUGB!u1%!#YU%E!#YU,j!#YUFEQ2?!$iv42W!s:&O!#YU6!$k&/!#YDD5]!zv$E!#Y=3BQ61O3S7G!#Y=4BQ1ZfA!#Y=1;!#Y=@C!~D$!#Y=@4i!#Y=;BQ61!#Y=/7G!#Y=,!sD%BO4S7HeQ7H!#Y=/CQ4i!#Y=2!$6_$!sW$IeQ7I!#Y=/E!#Y=$7JQ1NfC!#XE0!sE$2JO2S7K!vW,S7L!#YG$AQ3FQ!s3$!#YG5!sw$!u^$x!#YG5!sv%!sD&3!t#%!#YG/7MeQ7MeQ3NQ4!y1$!#YG@E!#YG-7NO3S7OeQ7O!#YG/DO2S7PQ1RfD!#YG$7Q!#YG'7PQ7Q!#YG&!#V{&!#YG%!#Vi,!#YG56=!#YG$7R!#YG$7R!#YG/7SeQ7SeQ3m!sP$qO2S7TeQ7T!#YG&~!#YG$7UeQ7U!#YG+GQ52!#YG$7V!#YG2F!#YG0F!#YG8G!#YG$GfCO3S7W!uJ&!#YG0G!sG,X!u\,!#YG052!#YG$7Y!tE0Q7Y!#YD352!#YD8!$nl$!#YD%!s1%!#YD37V!#YD/!sY%>O4S7ZeQ7Z!#YD?7N!#YD%IQ6E!#YD2H!#YD~!#YDK!#YG$P!%7_,7[!#YI@7\!#YID7]!#YI:!s@$O4S7^!#YIK!vd&fQ10Q6E!#YI47^!#YIH:Q4jQ7]O1S7_!#YI>7N!#YI%_O!#YI+`Q!$rx/!$3]27]!#Kq+!#Qm+!#U=':Q4r!tI&a!#N-':fIQ4u!s=&bO!#YIH5>Q!u407`Q!#V~?!tg-!#V~9a!#V~0!tW9!tU0!$4b$!#=C0Q1E!#YI'cO3S7dQ!$4U3!u;+6N!u;4!#=k'6MO3S7e!uI9L!sa$!w2-O!uI46N!uI-6NfL!uI5!tT'PQ7_!#YI-!tT'53!$4%?6P!tQ0!$3C+!#YI&6P!tQ/PfM!tQ3!vl1RQ1QQ7dQ!$2<34hQ5JQ7_!#YI-!tr+;Q1HfS!#JG3!$2R/6U!tx0!#Tl+!$7<'U!tx/UfP!tx4!tE3@!#Wd=QQ5O!t?0!$1}+!#YF'O!z//OfQ!t?1!v71X!v7'!$0v2!t`0GQ!$1Q1!t`-TQ6[!{i0!$1A+!$4g'[!uy/[fT!t`2!sr+UQ6^!uT0!$0F+!#YF&6^!sr/^fU!sr/!#YF6X!#E$0W!#QE-dQ!#QE:Z!#yPE!u&%WQ7!~a0!#V+,!#Y=&5f!wX/ffX!u&1!#G1/ZQ2@!$mM&7f!s=+=!#UR-S7g!#Xk2!sP/!#Q_'Z!#Q_/X!#Q_;h!#Xk-h!$,+$!#Xk>[Q2@!$1U&7i!s=+>!#Wt01!#Xk+g!#XkC]!#W='!s9+@Q2I!#WQ5?!#WQ8?Q2I!#WQ+!#XkB_Q2?f^!u8&j!s=+Bf0!s<&!#Xk:!#X+,A!#X+/!#Xk<`Q2?f_!t:&k!zL1_!zLIb!#XkM!uD-Q2W!uE+Q!#Xk/cO3S7lQ!#Xk:a!#Xk6mO2S7n!#Xk'lQ7n!#Xk5_!z20]!z2<oQ5gQ7\!#Xk/7[O1S7p!#Xk,p!#Xk1pO!#Xk'pQ!#Xk-c!#Xk7pQ7c!#Xk+2;!#Xk4p!#Xk+c!#XkDm!#Xk3!u=+!#Xk~!#Xk~!#Xk~Cf0f=!#Xk8B!#X&-B!#X&&!sE+C!sE/C!sE$!#V==DQ2?!%D+42W!s:&!#XG7E!#XG8!%EY&!#X<?D!tl%!#X<%F!#X<+7K!#X<FGQ2?!%>z%!t}1F!t}-!#X<1!$YY/!#X<=S7q!tZ&1HfD!#Tp%r!zT$F!#XI3DQ4xO3S7s!#XI4DQ1ZfC!#XI1=!#XI@EQ1NQ6y!#XI?6=!#XI;DQ4x!#XI0s!#XI,!sD%BO4S7teS7uQ7t!#XL/EQ6!&#R3!$,p$!sZ$veS7wQ7v!#XO/G!#XO%xQ1Nf!#X/%yQ!#XR-G!v`&z!v`,S7{!#XR$!~t$!s3$!#XR6x!#3$%4~!#XR'S7|!sG-z!sG-3!t&%!#XU0}eQ7}!#XU$~fG!#XUBF!#XU/~O3S80eQ80!#XU/FO2S81Q1RfF!#XU$82!#XU'81Q82!#XU%!#V1'!#XU$!#Uw-!#XU552!#XU$8!&Sj$Q83!#XU/84eQ84eQ3m!sP$qO2S85eS86Q85!#XX%6F!#XX$87eS88Q87!#X[+IQ5:!#X[$89!#X[2H!#X[0H!#X[8I!#X[$IfEO!%y-%!#XX1I!sD1!#XU5:!#XU$8:!#XU08:!#XU4:!#XU8!u=$!#XU':!#XU789!#XU/!sY%>O4S8;eS8<Q8;!#XX@~!#XX%KQ5=!#XX2J!#XX~!#XXN!#X[$O!#XW%8!&Ih%S8>!#X`@8?!#X`D8@!#X`:!s@$O4S8A!#X`L~!#X`+5=O2S8B!#Xc28A!#XcHBQ4jQ8@O1S8C!#Xc?~!#Xc$8CO!#Xc'8DQ!$bz/!$,O28@!$,O6!#Vz'BQ4r!tI&!%=n+BfKQ4u!s=&FO!#XcH6NQ!u408DQ!#V@?!tg-!#V@8!t_,6NfLQ!tW:Q!$/@4!#=_0Q1F!#Xc&8GO3S8H!$/^4!wQ,H!u;4!st&VQ77O3S8I!uI9N!sa$@!$/^6!w2+H!uI-5HfN!uI5!tT'JQ8C!#Xc,!tT+53Q6SO3S8J!tT9O!sa$@!$/s6!$31'J!tT/JfO!tT3Q!$/u48H!$/u44hQ5OQ8C!#Xf,!tu,;Q1HfU!$n`%8!z]:RQ5Q!t{0!$06+!$31'Q!t{/QfR!t{4!tH3@Q6YO3S8L!tB9SQ5T!tB0!$0^+!#Xl'T!tB/TfS!tB1!v=0!$0A$8HQ!$/h3!tc0GQ79O3S8M!tc9VQ7;!{u0!$06+!#Xo&7;!tc-7;fV!tc2!sr+WQ7>!sr/!$/;,!#Xo&7>!sr/>fW!sr/!xl1[!xl'\O!#X$6YQ7h!t;0!#UA+!#X$&6e!}~/efZ!t;1!#Fu/\Q2@!$_O&8N!s=+=!#Tg-S8O!#X$1!sP0!#Pt'\!#Pt/Z!#Pt:8P!#X$,8P!$'2$!#X$>]Q2@!#W-2>!#W-01!#W}&S8QQ8O!#X$C_!#VR'!s9+@Q2I!#Vf5?f0O6S8R!w5'!#Vi+?Q2I!#Vi'S8S!#X-CaQ2?f`!w2&T!s=+Bf0!s<&!#X-3S8U!tF'!#WJ+A!#WJ-S8V!#X4=bQ2?fa!u^10Q2W!s:&O3S8W!z,&!#X4:d!#X46S8XO!#X77!uM/Q2W!uN+S8YQ!#X:-!#8d$ZQ!#X::c!#X:58[O2S8\!#X:&8ZQ8\!#X:5a!zD0_!zD<]Q5gQ8?!#X:/8>O1S8^!#X:+8^!#X:08^O!#X:&8^Q!#X:,8G!#X:68^Q8G!$2#,2!&y?%!#X?18^!#X?'8G!#X?C8[!#X?2!uB,!#X?~!#X?~!#X?~Ef0f?!#X?0!#V/&GO!#V/'GQ!#TS'!#TI%G!yK$!#R3$!#Q]'!#QA-!#Q7%!sN$S8_!#Q7,!s3$!#Q7/!#Pt>G!#Pt28`eQ8`!#PtKG!#Pt-8aO3S8beQ8bQ!#O4$!#Nz$!#KqD8a!#Kq~!#Kqa3Q12Q!#K_+c!#K_Ad!#K_Ee!#K_;e!#K_%f!#K_K!vZ%!#KT5f!#KTNeO1S8g!#KT>8a!#KT%gO!#KT+h!#KTAe!#KTE!tI$i!#KT3!s=$jO!#KTL!u4/8h!#KTAe!#KTBi!#KT0!tW9!#KTEG!#KT'kO3S8l!#KTA!u;2!#KF@e!#KFBi!#KF0!u;3Q!#KF+g!#KF-hQ!#K8@e!#K8Bi!#K80!tF1!#K86l!#K8;g!#K8-hQ!#J|@e!#J|Bi!#J|0!tg2!t4,!#Jn?e!#JnBi!#Jn0!t4/!#Jn6l!#Jn8hQ!#J`@e!#J`Bi!#J`0!tU0!#J`1e!#J`Bi!#J`0!sr,!#J`6l!#J`@e!#J`Bi!#J`0!t;-!#H1-8RQ!#Fx'8UQ!#Ed1!#E4%lQ!#D^4!#D?2!}O$mQ!#Cf,m!#Cf5!#@x%d!#C<0cO1S8n!#C<,n!#C<1n!#C<+n!#C</k!#C<7nQ8k!#C<%2L!#C22n!#C2+k!#C2\d!#C2~!#C2~!#C2~!#C25!'2E'102!t,$!s'$!sF~!sFHQ2I!xY+7Q2@!s3/!#sh;9Q1Ng01[SO1f8!#NR3I!s:&!#un-!'/E$!'A@$Q23f:Q!'/i95kO!%r<,!#>x1!'/5%PQ!'/>-2R!%nJ,R!'+[%!sF$5kQ!'/5+Q2T!#s6%!#Ov&;!$0RBei2P5C104'!v0$Pi2Q4C104!sF$Qi2R3HF!%ky$!s+%;i2S2H!se%Si2T2H!'#m$Ti2U2!sP&Ui2V1M!s1$V!s+$A!s+$<o").
Qed.

(**       G06 r2 (   ): one case of [ib_disp_b] (the 11-15 text ran these steps as [all:] lines over the six cases) *)
Local Ltac ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq :=
  lazymatch type of H11 with
  | getr _ _ = zw ?k =>
      let e := eval vm_compute in (ibjt_off k) in
      (*                    the value is AddrU.a_inflateBack_1, the frame's FR + 96 cell (      G06 r2: by its name) *)
      symex s6u_segs ibD_C 20%nat [true] [RVal (ELit AddrU.a_inflateBack_1); RVal (ELit e)]
        [(2, EVar 32%nat); (11, ELit k)] [(32%nat, 2 ^ 63)] NoRegions [FR] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom) R' HR Hfr Hms
  end;
  try (eapply ib_cell_read8; [exact C96 | unfold IB_JTAB; lia | unfold IB_JTAB; lia]);
  try dside Hrod;
  match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPB" G end;
  exists R'; split;
    [lazymatch goal with |- msteps _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|];
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|];
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(** s7 = -2; in range (a1 <= 18): the table's entry, jr *)
Lemma ib_disp_b : forall (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (k = 0 \/ k = 2 \/ k = 5 \/ k = 9 \/ k = 17 \/ k = 18) ->
  rod6_clear M -> getr R 2 = zw FR -> getr R 11 = zw k -> 0 < FR < 2 ^ 63 -> cell s6u_segs M (FR + 96) 8 IB_JTAB ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom)
                    (mkst R' (zw (pcb_arm (k + TYPE))) M s6u_rom)
    /\ getr R' 26 = zw (-2) /\ (forall q, reg_in q [11; 12; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros k R M FR Hk Hrod H2 H11 HFR C96.
  (*       G06 r2 (   ): the six cases one sentence each, the same steps as the 11-15 text's [all:] lines *)
  destruct Hk as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
Qed.

(** one of the six modes in a1: its arm, with s2 = 0 and s7 = -2 *)
Lemma ib_disp : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  rod6_clear M -> getr R 2 = zw FR -> getr R 11 = zw m -> 0 < FR < 2 ^ 63 ->
  cell s6u_segs M (FR + 104) 8 (- TYPE) -> cell s6u_segs M (FR + 96) 8 IB_JTAB ->
  exists R', msteps s6u_segs (mkst R (zw pcb_disp) M s6u_rom) (mkst R' (zw (pcb_arm m)) M s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-2)
    /\ (forall q, reg_in q [11; 12; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros m R M FR Hm Hrod H2 H11 HFR C104 C96.
  assert (Hk : m - TYPE = 0 \/ m - TYPE = 2 \/ m - TYPE = 5 \/ m - TYPE = 9 \/ m - TYPE = 17 \/ m - TYPE = 18)
    by (unfold TYPE, STORED, TABLE, LEN, DONE, BAD in Hm |- *; lia).
  destruct (ib_disp_a m R M FR Hm H2 H11 HFR C104) as (R1 & MS1 & R1_11 & R1_18 & FR1).
  destruct (ib_disp_b (m - TYPE) R1 M FR Hk Hrod ltac:(rewrite (FR1 (2%bv : reg) eq_refl); exact H2) R1_11 HFR C96)
    as (R2 & MS2 & R2_23 & FR2).
  replace (m - TYPE + TYPE) with m in MS2 by lia.
  exists R2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
  split; [rewrite (FR2 (18%bv : reg) eq_refl); exact R1_18|]. split; [exact R2_23|].
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
