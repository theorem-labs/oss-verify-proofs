(*      SPEED EDITION (           ,           , proof only after the QA fix): nlia / lia with a fast path over the image-free numbers bundle NUMf / NUMr (the whole-context tactic as the fallback), the kept-register tauto over its one hypothesis first, the HMS premises one per goal; QA states the tables' shadow by AddrA name (the            ) *)
(* reloc14 04688e698e2218716568ce4a685a9253 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table, the composition's context (J6A/Callee6ia.itable_run6a r3's
   premises as Section hypotheses, the walk's four callee / heap hypotheses), the post as POST3, and the facts that
   ride along every step: SA (the image's cells, the static tables' shadow, the state's shadow, lens, mem_inv), the heap
   (aheap_frame_a), fk_keep_out, the post's agree_out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a CalleeFk6a BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA ItFpB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a FrameA RtCellsA ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Rod6a Callee6ia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItCtxa ItMemA It6a_1 It6a_7 It6a_21 It6a_22 It6a_23 It6a_24 It6a_25 It6a_25r.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_It6a_26 () := KReplay.lz_vm "#$l\I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24I6AF6ItCtxa5it_s1K!tx?2!sD=8positive!sKI3!t6@1!un<2leC9!ujT2E16MemRel:in_frangesC!w<19Datatypes3appI!sC;4prod00!w?c3D6A6FrameA8fake_outC;!sza6StackA7stk!su$!tqm6SM_STKC!zf76eq_ind!zh=of_na!uSd7ShadowA4nshz!t;<3subK!x%<list!z]/!xI81!vVc5AsanW5ABase7al_fake!szi;AFake_iface6FAKESZ!vuk9s!s-$_of!vz=div!vzB1C>!#4>e7It6a_263FXG4Main5nshz8!tg<7div_mod!z]83not!uI=ad!zw=3mul!sC<=mod_pos_bou!{c>2lt!#8'73and!#8+=!t+$neg!t+25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7BF!#6|<3pow!#3]cJ6A9Callee6ia7ITSTK_aK!#;I:1!#70;:comparison!vi>7!sL%eI4!sG&9micr!vA$:ZM!s1';!s\%!uE$!#<~3!{L30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#86=!ur$1!sF<6option02!t3E4!wF<8B!ul&C!z7@CZ!sT$Checker_sou!w{?bool00K!sFA1!t@A=!t@0C!zk<4findK!sq@!|D03!x$D5Psatz06!sOK4!wF>3Pol0!#F'@!t_L!y@=3nat!sEC1!vBN2!sRN1!#3l?3!sD@!}nG7!|xI!}jF!}CF5!t_F5!t_I5!#<?75False!#Hfh9!#AJ$Sym=!#AL'_div!u:F6!sJF2!sJF3!#Oy8or00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!|->N02I45stdpp9bitvector;definitions2bv!#;P=!#5z&0C8!w7T8PropExec4getrK!tTD1!#>[74True01C!se@4BvWf!#P?X:SymEx2Expr2zw!#H6j3SHBC:!srZJ6U8!#Ap&4cty6!#Ri_9!s7$_out!smZSymAux6fcells!#P|gSegs6a8s6a_segs!#X+g!#Jl%36SAVEDi!vQ`4cell!shY9!ye%Tac6reg_in!#TMm7sm_clob!#>WA2!tAofk_keep!#WZi8stk_shz0!v{V3Lib3Mem7mem_inv!#Q:x2SA!t#y7NUMr_of!{Sh8!t+%5r4NUMr!vkZ8RunConst4ATOP!#b{9x00I!t,U4LibA5ExecF7mstepsF!#99amkst!#d4n8IT_SMRET!#5#m7s6a_romI!zXyPR!#A-d!uy/;it_s1_range!#UDp6ITFR_a!#D^D7!#Zj78!#bI$_r!#>3@;bv_unsigned!#3V]5wr_at!~Sy8nshz_stk!#;%n5<!u$$_mapped!#LlJ5!sOK7!#<}o7blk_SUr!s{h5ItFpB6win!#<Ge!sx3sh!#3frMS!#3fe!vl1su_clob!#k+kshz0!#:0p5rngR1!szq3QAx!sxrFOx!unv2!#>zyW2_norm!u$v3!u$zSA_step!#8-75proj!y9d2Sp:!{,%KitA8shz0_!#ru4!#kN,!#nty9!tH$ke!uc?2!ucwapp!#@Kf!#Py&a6A!#xL$!#k%:<eq_decidable!#40b!#Ys%WrA3shw!v=q7shw_sub!#<co:!#<c$grow!#?SU6Common7RunDraw:atop!#BX%!w5;>pow_pos_nonnegI!#Xk<!#o|<:pow!sf&!#g$59SatDivModCZ_div!sP&!sW'!#XYjshz!zfp8!sL$win!tpk!#3B%hz!swdLayoutA8amem_rng!#uE9x01!#WF_6!#D%$!t}k:HIGHMEM_LOK!#bn:2!#N|U5Hoare;ret_ok_even!#`1c:u_zw_small!t_\6!t_%!zRhRtCellsA9rt_c!s0$!s}dJ6A5Rod6a;rod6a_clear!yE`5!#`H$!#bmT8ZlibSpec6zmodel6ZIface7arr_ge!#b-V!#Uo,3rng!wJg!#Q,%F6a<!#I=$ad_rng!#j^@3Sem7reg!u=$!#4Kn=!sL$me!#`8$!w}Y7MemFill6fill!#R:W!sk-5ms_b!#;Qh!#MC$;!w++!#]cr5rngR4!#I_qW4g!zfa=!#]W%_trans!$4hyEpc15!~C`7!$@=%I!#zd?0!u6y:cells!#G'$!#H3xcell!t-%!#4uk3arr!stf8Inftrees=it_zero_count!tvm8arr_m!$>\e!#FN/@!wy$0_of_!#3m%!u#e;ItableModelB!v+0_spec!t0r;itm!t+&k!t%r=!t%-_0K!#fN{!#Xvh6!t%$13KCbK!svjMemA3itb!#}'92or!u2m!t:$ITW!#@/qlen!v|n73SV0!#7G_>!s7$_out_refl!zpr?!zp/l!#H8Z!#~&%;!#~&$_cons!so`:!so&nil!yDo5ITMEM!#9`x!ur'!#Zo$!#S:%5Lists4List2In!#<2y!$$G$_rng!#<2yheap_ste!$2N,!uO%7ListDef6Foral!$#$e!$Q>$=AMalloc!$Q@$=aclient!#XE%!#@5;fst!sC=snd!#;Lo7acr!#_/f!s{0>!s{&_!$8e$!w4C!$L%,!sG9!#3~`?!#3~+!#F@}3FO3!tu`@!tu,weake!|tz6FO3!#L#j!x^'<fk!v}~!v}$6areas3!u,x!sN$!t$p=not_lbkeep_hi!t%p;!u'&kee!}kq6!t~%!x,yD!v/-stk!~v%".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Local Ltac nlia := Z.to_euclidean_division_equations; lia.
(*      SPEED EDITION (           , proof only): nlia with a fast path. With the image-free numbers bundle NUMf / NUMr
   (It6a_25r) in the context, first nlia over that bundle alone; else, or when that fails, nlia over the whole context *)
Local Ltac nlia_k :=
  first [ solve [ match goal with NM : NUMf _ _ _ _ _ _ |- _ =>
                    clear - NM; unfold NUMf in NM; try unfold Callee6a.AM_STK in *; nlia end ]
        | solve [ match goal with NM : NUMr _ _ _ _ |- _ =>
                    clear - NM; unfold NUMr in NM; try unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *;
                    nlia end ]
        | nlia ].
(* lia with the same fast path; the plain lia (as before) as the fallback *)
Local Ltac lia_k :=
  first [ solve [ match goal with NM : NUMf _ _ _ _ _ _ |- _ =>
                    clear - NM; unfold NUMf in NM; try unfold Callee6a.AM_STK in *; nlia end ]
        | solve [ match goal with NM : NUMr _ _ _ _ |- _ =>
                    clear - NM; unfold NUMr in NM; try unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *;
                    nlia end ]
        | lia ].

Section Main.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Context {L : ABase.alayout} {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint}
        {st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate} {LB : list ABase.ablock}
        {M : word -> option byte} {R : bvmap 5 word} {ty : codetype}
        {S lo codes nx bits pb usp : Z} {ra : word} {lens tbl work : arr}.
Hypothesis Gpb : pb = S + 136 \/ pb = S + 140.
Hypothesis GS0 : 0 < S.
Hypothesis GS16 : S mod 16 = 0.
Hypothesis Gu0 : ATOP + 4096 + ITSTK_a <= usp.
Hypothesis Gu16 : usp mod 16 = 0.
Hypothesis GSu : S + 7176 <= usp - ITSTK_a.
Hypothesis Gak : amem_rng (usp - ITSTK_a) ITSTK_a.
Hypothesis Glb : forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b).
Hypothesis Gfk : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).
Hypothesis GSb : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + 7176 <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis GSf : S + 7176 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S.
(* the rest of r3's premises the prologue reads *)
Hypothesis Gms : mapped M (usp - ITSTK_a) ITSTK_a.
Hypothesis GmS : mapped M S 7176.
Hypothesis GaS : amem_rng S 7176.
Hypothesis Gzk : stk_shz0 s6a_segs M usp ITSTK_a.
Hypothesis Gcl : cells s6a_segs M (S + 168) 2 2 320 (arr_get lens).
Hypothesis Gct : cells s6a_segs M (S + 1384) 4 4 1444 (arr_get tbl).
Hypothesis Gcw : cells s6a_segs M (S + 808) 2 2 288 (arr_get work).
Hypothesis Gcn : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx).
Hypothesis Gcp : cell s6a_segs M pb 4 bits.
Hypothesis Gll : arr_len lens = 320.
Hypothesis Glt : arr_len tbl = 1444.
Hypothesis Glw : arr_len work = 288.
Hypothesis Gbl : forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536.
Hypothesis Gbt : forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32.
Hypothesis Gbw : forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536.
Hypothesis Glo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288.
Hypothesis GL15 : forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15.
Hypothesis HMS : CalleeFk6a.asan_memset_run6aFk.
(* and the rest the return path and the post read *)
Hypothesis G1 : getr R 1 = ra.
Hypothesis GRET : ret_ok ra.
Hypothesis G2 : getr R 2 = zw usp.
Hypothesis GtyC : ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7).
Hypothesis GtyD : ty = DISTS -> codes <= 32.
Hypothesis Gbits : 1 <= bits <= 15.
Hypothesis Gnx : 0 <= nx /\ nx + InftreesCoverage.it_room ty <= 1444.
Hypothesis Gwk : stk_shw s6a_segs M usp ITSTK_a.
Hypothesis HFR : fake_release_a AHEAPa.
(* the footprint (       , I6AF): the image, the fake region (afake_rng), the callees' stack and its shadow, the state
   and its shadow, the static tables' shadow *)
Hypothesis FpI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis FpK : AFake_iface.afake_rng L RNG.
Hypothesis FpU : rng RNG (usp - ITSTK_a) ITSTK_a.
Hypothesis FpUs : rng RNG ((usp - ITSTK_a) / 2 ^ 3 + 2147450880) (ITSTK_a / 8).
Hypothesis FpS : rng RNG S 7176.
Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
Hypothesis FpT : rng RNG (AddrA.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44.

Local Ltac mlia := nlia_k.

(** the post's write sets *)
Definition areas3 : franges := [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)].
Definition FO3 : franges := fake_out L ++ stk_out usp ITSTK_a ++ areas3.

(** the arithmetic every step uses *)
Lemma usp47 : usp <= 2 ^ 47.
Proof.
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  unfold amem_rng, SHB, HIGHMEM_LO in Gak. lia.
Qed.

Lemma S_win : AddrA.img_hi <= S /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ S + 7176 <= ATOP.
Proof.
  destruct GSb as (b & Hb & H1 & H2). specialize (Glb b Hb).
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX in *.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Glb. lia.
Qed.

Lemma fake_win : AddrA.img_hi <= ABase.al_fake L /\ ABase.al_fake L + AFake_iface.FAKESZ <= ATOP
  /\ (ABase.al_fake L + AFake_iface.FAKESZ <= 0x7fff7000 \/ 0x10007fff8000 <= ABase.al_fake L).
Proof.
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX in *.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk. lia.
Qed.

(** SA: what every write of the walk leaves alone *)
Definition SA (m : word -> option byte) : Prop :=
  rt_cellsA m /\ rod6a_clear m
  /\ shz s6a_segs m AddrA.d_inflate_table__lbase 62 /\ shz s6a_segs m AddrA.d_inflate_table__lext 62 /\ shz0 s6a_segs m AddrA.d_inflate_table__dbase 64 /\ shz0 s6a_segs m AddrA.d_inflate_table__dext 64
  /\ shz0 s6a_segs m S 7176 /\ cells s6a_segs m (S + 168) 2 2 320 (arr_get lens)
  /\ Mem.mem_inv s6a_segs m.

(* a written byte: off the image, apart from the state's shadow, the tables' shadow and lens *)
Definition QA (x : Z) : Prop :=
  AddrA.img_hi <= x /\ (x < S / 8 + SHB \/ S / 8 + SHB + 897 <= x)
  /\ (x < shadow_of AddrA.d_inflate_table__lbase \/ shadow_of (AddrA.d_inflate_table__dext + 0x40) <= x)
  /\ (x < S + 168 \/ S + 808 <= x).
(*             (the            ,         's derived-literal scan): the static tables' shadow ends above, and the four
   tables' shadow below, by AddrA name; the 11-15 text had that image's derived decimals. tsh_num H evaluates those terms
   in H (vm_compute), so no decimal stands in the text. *)
Local Ltac tsh_num H :=
  let ch t := let v := eval vm_compute in t in try change t with v in H in
  ch (shadow_of AddrA.d_inflate_table__lbase); ch (shadow_of AddrA.d_inflate_table__lext);
  ch (shadow_of AddrA.d_inflate_table__dbase); ch (shadow_of AddrA.d_inflate_table__dext);
  ch (shadow_of (AddrA.d_inflate_table__dext + 0x40));
  ch (Z.of_nat (nshz AddrA.d_inflate_table__lbase 62)); ch (Z.of_nat (nshz AddrA.d_inflate_table__lext 62));
  ch (Z.of_nat (nshz AddrA.d_inflate_table__dbase 64)); ch (Z.of_nat (nshz AddrA.d_inflate_table__dext 64)).

Lemma SA_step : forall F m m', SA m -> agree_out F m m' -> (forall x, in_franges F x -> QA x) -> SA m'.
Proof.
  intros F m m' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) AG HQ.
  assert (OI : offimg_fr F) by (intros x Hx; exact (proj1 (HQ x Hx))).
  assert (DJ : forall a n, (forall x, a <= x < a + n -> QA x -> False) -> disj_franges F a n)
    by (intros a n H x Hx Hin; exact (H x Hx (HQ x Hin))).
  assert (ES : shadow_of S = S / 8 + SHB) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EN : Z.of_nat (nshz S 7176) = 897).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - GS0 GS16.
    rewrite Z2Nat.id by (nlia_k). nlia_k. }
  split; [eapply rt_cellsA_off; eassumption|].
  split; [eapply rod_off; eassumption|].
  split; [eapply shz_agree; [lia | lia | exact AG | | exact H3];
          apply DJ; intros x Hx (_ & _ & Q & _); tsh_num Hx; tsh_num Q; clear - Hx Q; lia|].
  split; [eapply shz_agree; [lia | lia | exact AG | | exact H4];
          apply DJ; intros x Hx (_ & _ & Q & _); tsh_num Hx; tsh_num Q; clear - Hx Q; lia|].
  split; [eapply shz0_agree; [exact AG | | exact H5];
          apply DJ; intros x Hx (_ & _ & Q & _); tsh_num Hx; tsh_num Q; clear - Hx Q; lia|].
  split; [eapply shz0_agree; [exact AG | | exact H6];
          apply DJ; intros x Hx (_ & _ & Q & _); tsh_num Hx; tsh_num Q; clear - Hx Q; lia|].
  split.
  { eapply shz0_agree; [exact AG | | exact H7]. apply DJ. intros x Hx (_ & Q & _).
    rewrite ES, EN in Hx. clear - Hx Q. lia. }
  split.
  { pose proof S_win as SW. pose proof (@ATOP_range rc) as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
    eapply cells_agree_out; [exact AG | | lia | lia | lia | exact H8]. apply DJ. intros x Hx (_ & _ & _ & Q).
    clear - Hx Q. lia. }
  eapply mem_inv_off; eassumption.
Qed.

(** the heap across a step whose writes are client ranges *)
Lemma heap_step : forall LB' F m m', AHEAPa L RNG st LB' m -> agree_out F m m' -> (forall x, m x <> None -> m' x <> None) ->
  Forall (fun p => AMalloc_iface.aclient_range CI LB' (ATOP + 4096) (fst p) (snd p)) F -> AHEAPa L RNG st LB' m'.
Proof.
  intros LB' F m m' H AG G FA.
  exact (HFH L RNG st LB' m m' (ivls F) H (munch_of_agree F m m' AG) (ShadowKitA.wmono_grow s6a_segs m m' G)
           (acr_ivls CI LB' F FA)).
Qed.

Lemma nshz_stk : Z.of_nat (nshz (usp - ITSTK_a) ITSTK_a) = 562.
Proof.
  unfold nshz, ITSTK_a, ITFR_a, Callee6a.AM_STK. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof Gu16 as H. pose proof Gu0 as H0. clear - H H0. pose proof (@ATOP_range rc). unfold ATOP_MIN in *.
  unfold ITSTK_a, ITFR_a, Callee6a.AM_STK in H0.
  rewrite Z2Nat.id by (nlia_k). nlia_k.
Qed.

Lemma FO3_of : forall x, in_franges (FOx (ABase.al_fake L) usp S pb) x -> in_franges FO3 x.
Proof.
  intros x Hx. unfold FO3, areas3, fake_out, stk_out. rewrite nshz_stk.
  rewrite !shadow_of_div. cbn [app in_franges FOx] in *. unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK.
  change (2 ^ 3) with 8. change (11571200 / 8) with 1446400. change (224 + 16 + 160 + 4096) with 4496. clear - Hx. lia.
Qed.

Local Notation s1 := (it_s1 usp).
Local Notation FKB2 F := (ABase.mkABlock (ABase.ABFake 2) F 256).

(** the fake path at +0x15c: what body_run takes, and what the return path and the post need *)
Record PF (m4 : word -> option byte) (R4 : bvmap 5 word) (F FL : Z) : Prop := MkPF {
  pf_KC : KCb s1 s1 pb S lo codes F (Callee6i.cty6 ty) R4;
  pf_r8 : getr R4 8 = zw usp;
  pf_r18 : getr R4 18 = zw F;
  pf_r26 : getr R4 26 = zw (F / 2 ^ 3 + 2147450880);
  pf_r3 : getr R4 3 = getr R 3;
  pf_r4 : getr R4 4 = getr R 4;
  pf_B : itb m4 S lo codes pb F s1 lens;
  pf_IM : ITMEM m4 S pb F s1 32768 m4 (itm_count_k lens lo 0) work tbl (S + 1384 + 4 * nx) bits (SV0 S F);
  pf_SA : SA m4;
  pf_sv : fcells s6a_segs (usp - 224) m4 (SAVEDi R);
  pf_heap : AHEAPa L RNG st (FKB2 F :: LB) m4;
  pf_ag : agree_out FO3 M m4;
  pf_fk : fk_keep_out areas3 LB M m4;
  pf_gr : forall x, M x <> None -> m4 x <> None;
  pf_stk : stk_shz0 s6a_segs m4 usp ITSTK_a;
  pf_num : NUMf usp s1 S (ABase.al_fake L) F FL;
  pf_Fw : ABase.ablk F (F + 256);
  pf_apart : forall a, (F <= a < F + 256 \/ a = FL) -> ~ ABase.in_block LB a;
  pf_cfl : cell s6a_segs m4 (F + 248) 8 FL;
  pf_wfl : Mem.wr_at s6a_segs m4 FL 1;
  pf_wF : Mem.wr_at s6a_segs m4 F 256;
  pf_shw : shw s6a_segs m4 F 256
}.

(** keeping facts across a step from the written ranges' positions *)
Lemma cells_keep : forall F m m' P sd w n f, cells s6a_segs m P sd w n f -> agree_out F m m' ->
  (forall x, in_franges F x -> x < P \/ P + sd * n <= x) -> Z.of_nat w <= sd -> 0 <= P -> P + sd * n <= 2 ^ 64 ->
  cells s6a_segs m' P sd w n f.
Proof. intros F m m' P sd w n f H AG HF Hw H0 H1. eapply cells_agree_out; [exact AG | | exact Hw | exact H0 | exact H1 | exact H].
  intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma cell_keep : forall F m m' a w v, cell s6a_segs m a w v -> agree_out F m m' ->
  (forall x, in_franges F x -> x < a \/ a + Z.of_nat w <= x) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs m' a w v.
Proof. intros F m m' a w v H AG HF H0 H1. eapply cell_agree_out; [exact AG | | exact H0 | exact H1 | exact H].
  intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma fcells_keep : forall F m m' sp l a0 a1, fcells s6a_segs sp m l -> agree_out F m m' ->
  (forall e, In e l -> let '(o, w, _) := e in a0 <= sp + o /\ sp + o + Z.of_nat w <= a1) ->
  (forall x, in_franges F x -> x < a0 \/ a1 <= x) -> 0 <= a0 -> a1 <= 2 ^ 64 -> fcells s6a_segs sp m' l.
Proof.
  intros F m m' sp l a0 a1 H AG Hl HF H0 H1. unfold fcells in *. rewrite Forall_forall in *.
  intros [[o w] v] Hin. specialize (H _ Hin). specialize (Hl _ Hin). cbv beta iota in *.
  eapply cell_keep; [exact H | exact AG | | lia | lia]. intros x Hx. specialize (HF x Hx). lia.
Qed.

Lemma SAVEDi_rng : forall regs0 e, In e (SAVEDi regs0) -> let '(o, w, _) := e in 120 <= o /\ o + Z.of_nat w <= 224.
Proof. intros regs0 e He. unfold SAVEDi in He. cbv beta zeta in He. repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He. Qed.

Lemma shz0_keep : forall F m m' P len, shz0 s6a_segs m P len -> agree_out F m m' ->
  (forall x, in_franges F x -> x < shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= x) -> shz0 s6a_segs m' P len.
Proof. intros F m m' P len H AG HF. eapply shz0_agree; [exact AG | | exact H]. intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma nshz8 : forall P len, 0 <= P -> P mod 8 = 0 -> 0 < len -> len mod 8 = 0 -> Z.of_nat (nshz P len) = len / 8.
Proof.
  intros P len H0 H8 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (nlia_k). nlia_k.
Qed.

(* the stack window's shadow is not the live blocks' footprint *)
Lemma not_lbkeep_stkshadow : forall x b0, lb_ablk LB -> ATOP + 8 <= b0 -> b0 mod 8 = 0 ->
  b0 / 8 + 2147450880 <= x < 2 ^ 44 + 2147450880 -> ~ lbkeep LB x.
Proof.
  intros x b0 LK H1 H8 Hx.
  replace x with (shadow_of (8 * (x - 2147450880))).
  - apply not_lbkeep_shadow_hi; [exact LK | nlia_k].
  - rewrite shadow_of_div. change (2 ^ 3) with 8. nlia_k.
Qed.

Lemma lb_ablk_LB : lb_ablk LB.
Proof. exact Glb. Qed.

Lemma Epc15 : zw IT_MSRET = ((waddr! (AddrA.f_inflate_table + 0x15c)) : word).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(* stack_malloc's and __asan_memset's write lists, normalized *)
Lemma W2_norm : forall x, s1 mod 32 = 0 -> 4096 <= s1 -> in_franges (fake_out L ++ stk_out s1 SM_STK) x ->
  in_franges [(ABase.al_fake L, 11571200); (ABase.al_fake L / 8 + 2147450880, 1446400); (s1 - 4096, 4096);
              ((s1 - 4096) / 8 + 2147450880, 512)] x.
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_26 ()) [] "#$_?p%1p%2p%3p%4p'2g0000S10g000NS11Q!s1%hS12g001HS13p,3uspO1g002ZS14g0038S15Q!s%-g003]S16O1O1S17O1S18O1S19O1S1:O1S1;O2S1<g004BS1=O3g004`S1>Q14Q!sr1!s%':O1!s$%S1?!s1,@Q!t`,O2g005<S1Ag006DS1Bg006aQ10Q10O2S1Cg007Ap,1L!u5$8UQ!uE09dO2O3f2!sn$;6S1D!uu%;Rg00<2g00=?S1E!s[-Q1@O2S1F!s-$O1!t8$AQ1BQ!t9$=\S1G!s1%><S1H!tW%g00>\S1I!tU+@0S1JO4S1KQ!sU$Q!sP-AIS1LQ!sS'O1S1Mg00B[S1NQ1J!vK$!vw$OO2S1PO4g00C8S1QQ1CO1S1RO3O3S1S!t#2Q!u$%4S1T!s@4LQ1FO1S1Uf0O4Q!sh%O3f4O2i201zpB0120f0Q1NQ1@Q!tG%Vg00CX!s|%g00E4S1W!tm$!sD$Xg00EUS1YQ!yf$Q1OQ1=O3S1ZO1S1[!s<'Jg00EnS1\g00FKS1]!sO$PO2Q12!ss,^O2O3pB1!ze$_g00FhS1`!sF,ag00GOS1bQ1=!s9&cg00GkS1dQ1>!s<$^O2Q1bQ1^!sG$O2!su'eg00HFS1f!su,g!sO$!u#$2S1hQ1d!s7'!sk$>!sk$=!sk/ig00HmS1j!sk,kQ1Z!u\'P!ur$!sS'lg00ISS1m!sS,n!sS-^Q1J!sS,o!sd$!s=%0Q1W!|95g00J9S1p!s7'p!sC-p!s+'7!y^%q!|R'!s$7S1rg00J^!t1'!~#$!s3$p!s3&O2S1sO2S1tQ!xG,s!xG&uO1S1v!s<'rQ1\Q1]!sE$N!s5$!s_$w!xH&!s6'x!xH/yQ1`!sA,zQ!x>&!s4${Q!x9,x!x9&x!sB$!wL,|Q1f!sf,}!sJ$s!x4&~!x4's!sf&>!sf$!x4/20Q1j!sf+21Q1u!uD'w!x//22Q1m!sN,3!sN-xQ1r!sN,4!s_$!s=%0Q1Wp,1S!s[&5Q!vI'!s;%!vJ,!sK-6!vK$!s7-7!vL-28Q1`!sB-9Q!vB/27!vB%27!vB12:Q1f!s\-;Q!v8/!s\%>!s\$!v80<Q1j!s\-=!ui,26!v90>Q1m!sO-?!sO-7p,1S!sP,@!sa$0!t:$!{?%E!#6_$g00K;S2AO2S2B!sn&C!vM+Q2B!yp0!sI+D!yp%!s6+E!vJ/FQ1`!sA,G!vI1E!vI&E!vI2HQ1f!s[,I!vH1E!vH&E!vH2JQ1j!s[,K!uv-D!vG0LQ1m!sN,M!sN-EQ2B!sN,N!s_$!s=$!vE%2A!#3:$2OQ!#6E'2A!v2'O!v2$!sI'!#6F%!s6+Q!v2/R!v2$!sA'SQ1c!v2-Q!v2&Q!#6+02T!v2$!s['UQ!#5t-!s[%>!s[$!v20V!v2$!s['W!#5B+2!#5o/2X!v2$!sN'Y!sN-QQ2A!sN,Z!s_$!s=$!yQ&!#=2,;O2S2[!#4N,;!#4N$2\O1!s9'!sU-!vU%;Q1N!sl5]O2Q1<!vR/^Q1`!sN5_!#4X&!s4$`!#4X,<!#4X%<!sB$!v0,aQ1f!sn5b!sR$!t~$2!vu';!sk&>!sk$!vu0cQ1j!sk5dQ2\!vU']!v}0eQ1m!sV5f!sV,1<!#B6-!s^+g!so$!sE%!#4u$3uspQ14Q19O1S2hO2S2i!w8,2h!w8&jO1S2k!#5=&!s[%!w6$2hQ1N!s8&!se%l!#5A%!s9-m!w?/nQ1`!sD0o!w:&!s4%p!zy-m!zy&m!sB$!vM,qQ1f!si0r!sM$!t{$2S2s!w8&2h!si&>Q2m!w82tQ1j!si0uQ2j!ul'l!w30vQ1m!sQ0w!sQ-!s@&!sT,x!se$0!t@$!#8x'!s^%yQ!va,!#8x'!v_&!sK+z!#8x+!s7%{!v[/|!#8x&!sB%}Q!vN0{!vN&{!vN2~!#8x&!s\$30Q!vA0{!vA&{!vA131!#8x&!s\%2!ul-z!v?/33!#8x&!sO%4!sO-{!#8x/35!sa$0!t:$0f5g00LQS36g00LkS37g00MQS38!x|'O2Q2peS39O1S3:!u_+f0O2S3;Q1bf0!sN&S3<f=Q!sO%=!sO,8!v/$f8!sL+>fEQ36Q37Q!t4%!~&%Q2`eO1S3?!s`,@!s`%@!sH&S3@fM!s`1O!s`$1ceS3AO1S3B!sc,H!sc%H!sK&S3CfU!sc1s!sc%{eS3DO1S3E!sc,P!sc%P!sK&S3Ff]Q!sL%G!sL,X!sL%X!sL+Hfe!sL&I!sL,`!sL%`!sL+JfmQ!t}%K!sL,h!sL%h!t}+L!zy$Qg00N2S3MO1g00N^S3NQ!s3&O>S3OQ10f!#Nr$O\S3PQ10!sB$P:S3Qg00P^S3R!s;'QIS3Sg00QhS3TQ3Tg00RHS3Ug00RhS3VQ!sQ&Q3SQ!sG$Q!sB$SLS3W!#M`$T7S3X!tf$@O2S3Yg00TZS3Zg00UAS3[!sA$6O2S3\O4g00UdS3]O7g00VDS3^Q3TO1Q!t79Q!t2$Q!t,&=O2S3_Q!t$$VfS3`!sB$\Q3YO3O4Q3]O7O8g00WI!sr,UO2S3ag00Wkf0f2Q!{9$X]S3bg00Y=S3cO2Q11Q!s6%]f0f2O2Q3cO3dg00ZI!tG%f1O3O4S3di214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$>Q1@f0!~7%1=Q1Ef!#RJ$!~<'pB1124f!#</-frO2i257__arith!t%$5i262H1!s2$6i272H6!s2$7i283H1!s?%8i293H1!s@%9i2:3H2!s@%:i2;3H2!s@%;i2<3H3!s@%<i2=3H37!s3$=i2>2r!sL%>i2?2q!s2%?i2@3H40!s3$@i2A3H39!s3$Ai2B3H38!s3$B!sk'C3H3!s`%Ci2D2r5!s2$Di2E2q!s2%Ei2F3H3!s3%Fi2G3H34!s3$Gi2H3H33!s3$H!tr'I3H3!tM%Ii2J2r!sR%Ji2K2q!s2%Ki2L3H2!te%Li2M3H2!te%Mi2N3H2!uY%N!s+$;i2O3H2!tM%Oi2P2r!t?%Pi2Q2q!s2%Qi2R3H2!t,%Ri2S3H2!s@%Si2T3H22!s3$T!s+$:i2U3H2!tr%Ui2V2r!sE%Vi2W2q!s2%Wi2X3H1!tr%Xi2Y3H1!tr%Yi2Z3H1!tr%Z!s+$9i2[3H1!tr%[i2\2r!wy%\i2]2q!s2%]i2^3H1!tr%^i2_3H1!tr%_i2`3H1!tG%`!s+$8i2a3H1!tr%ai2b2r!s2%bi2c2q!s2%ci2d2H!tq%di2e2H!tp%ei2f2H!to%!{v%7i2g2H!tn%gi2h1r!s1$hi2i1q!s1$ii2j2H!tk%ji2k2H!tj%ki2l2H!ti%l!s+$6i2m1!x\%mQ1WQ1FQ1OO2!#H]+1F!#H]/!sF&S3eO!#R[$!s6'f!#=;+Q1`!sn,!#HW,3f!#=4$3f!#HW/Q1f!sU,!#HQ,!sU%>!sU$!#=,,Q1j!sU,!#G{&3e!#<~,Q1m!sH6fQ1F!sH+3e!s:'0Q1XQ1_Q1aQ1eQ1gQ1iQ1kQ1lQ1nQ!#WX2tQ1yQ1zQ1|Q1}Q20Q21Q22Q23Q!#R~125Q28Q29Q2:Q2;Q2<Q2=Q2>Q2?Q!#P;12CQ2FQ2GQ2HQ2IQ2JQ2KQ2LQ2MQ!#MF12OQ2RQ2SQ2TQ2UQ2VQ2WQ2XQ2YQ!#Jd12[Q2^Q2_Q2aQ2bQ2cQ2dQ2eQ2fQ!#G#12iQ2nQ2oQ2qQ2rQ2tQ2uQ2vQ2wQ!#CN12yQ2|Q2}Q2~Q30Q31Q32Q33Q34Q!#@c0Q3:Q3<Q3=Q3>Q3?Q3@Q3BQ3CQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ3Lfu!#<~%g!#<~+p!#<~$p!#<~'h!u%$!s%/GQ3Mg00ZhS3ig00[TS3j!#;n$\=S3k!s1&f!s-%]G!#[;$2S3lg00]eS3m!s@%^NS3nQ!s%-g00^mS3oO1O1S3pO1S3q!s2%rO2O3Q!t4$Q!se$Q3qO2S3s!s:1pO2S3tQ!tQ$Q3l!s='nQ!sz$2S3uO3S3v!#bt$Q3i!sd1nQ3rO1O2!s<'!sl+s!tJ,tQ3u!se%g00_L!s='u!sj'oO2S3w!sD$`8O2S3x!#BJ$QQ3MO1O3Q!#@U+`dS3y!s[$!s+5OQ10f!wD$zf5g00aBS3{Q10O1O4f5Q!s20!s^44O2S3|!sM9!s8%f5!sQ&5O2S3}O4O4O4f1!tX<3O2!su3!s27O4Q!#Bh%Q3Q!#@z8Q!#BJ9a`S3~!sY9!#AlE;O2S40g00bDS41Q3_!#Aa&6Q!#B[H!#CG$pQ18!y>$42Q41g00bkS43!zk%cNS44Q10Q4!sU+!#d@$p!#c],1S45O1!zj%!sJ%9O2S46!#CB,!t_,!v%;d1S47!v%V_Q3ZQ3\!t8&!sSB\g00dUS48!va'OO2S49!tu'7S4:!txB!s=<!x5V49Q!w}1S4;!x$J`!sf$2Q3YO3Q41Q!wv$Q!wq&9!wM'q!wZ%\O3S4<!wRK!u&B6!u&0!t}J\!s[0S4=O8!s$%Q3aQ3dpB21!#F=%!#>h$3!#G}$i2n4__x2!s4$ni2o4__x!sB%oi2p4__x4!s4$pi2q4__x5!s4$qQ!#7a12\g00e<S4>!#=E&1!~>$!#]V'f5O2f2!#?6-!#8f&1!#8f$1!#Q2'ZQ!sl'S4?!#@@&Ef5Q1@O2!#@G'f6O2f3!sw/!t@$4!#Zy$4@Q4@!#J3'!s+5124!s+$n!s+$o!s+$p!s+$qf0fIfs!#Ja-HfrfNf1fxf{O!#CR$!#C-$!#JT%!s+$!#C^$!sD%:!s+$;!s+$<!s+$=i2r3H4!wA%ri2s2r!s]%si2t2q!s2%ti2u3H4!t&%ui2v3H4!#Cu$vi2w3H4!#Cv$w!sk'x3H4!xA%x!s+$>!s+$?!s+$@!s+$A!s+$!#Jh%!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#J@%!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!#Ip%!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!#IH%!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#Hx%!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!#HP%!s+$a!s+$b!s+$c!s+$!{S%e!s+$!#H'%!s+$g!s+$!#Oi$i!s+$j!s+$k!s+$!#Ga%!s+$m!#Dn~!#Dn~!#Dn~!#Dn~!#Dn2!#@f&!#@d&!#>I&!#>E+!#:PA48Q3Y!#6@'!#5X8!#j3&@O2f!#Nm$!~5T!s+$!}-~!}-~!}-~!}-_W!$'F&!#Qd,@!#Qd,V!#QY%!$'k%4A!#QY1@!#QY44A!#QY$4A!#QY4@!#QY4!sU%>!sU$!#QY2@!#Q711V!#QY2!sH34AQ1@!sH,V!s:'!#QY~!#QY~!#QY~!#QY~!#QY3Q3gQ!#Q9+GQ3M!#Nv,vQ3w!#O//sQ3tO3Q!#N4:!#LI0!#Lz%2!s<1zf2!#LL,!s2-!#M8$!s4'!#LXB!#Gf[!#FxKYQ41Q!#FL6!#E'$!#E#@!#Dw$!vu'dQ!#o7&!#Cc%!#CW+!~3,f3!#DI21Q10f2!|i-!#C>4f0fsfrf1fxO!#AZ$!#7bX!#_L$s!s+$!#hF$u!s+$v!s+$w!sJ-!#BB~!#BB~!#BB~!#BB_O6O6!$?>'Q!$=d+!$=S4UQ1V!$=L'S4BO3f3O2Q1D!sD$M!s+$!sn+!sb%!$?[2f0Q1P!sj+Q!sj$5O2!$>6+\Q1N!$?x'Q1sO2!$C:<!s%;p!s%E45O1!s$YS4CO2S4Dg00eYS4E!$Au,!vf0!uv9Q4D!uw/S4F!uz%4!vf,U!vf04F!wV;f0!wU/O3f6!vf5F!v`%!u%%GQ4EQ1F!tv1!t-=Q4G!t/25O2p-!#aa10!#DQ4!#6k-|!#6k/!sC+}f3!#\DMg00g5S4H!#6M8!#YAV\Q3Z!#[+,!#cE$4I!#YQG4IQ48!#W,%3\!#YU&4!zYL!s/2!zq/!$AB&S4JO!zGDO1S4K!s1,LO2!#\t+7S4MQ!vOn!ud&!#_+'!vO$!uq&!ys%NO3S4OQ3ZQ!veV4O!ve,4KO1S4P!uD2Q!uDo!#|c%!uD%7O!#\J$S4R!u4[R!#}T/7S4S!wB{4JO2Q!w2%T!t|[T!zq-?O1S4U!w22Vg00gY!su7O5O7!s$%!#?r+!u_:!z==!x9=!vU=Vg00h=!sB7f7O6!tc'!#AJH!#_;$!#_3$!#_'$i2y4__p!$$p$y!#594g00haS4W!#L9$f0!#^i,\f0Q!}1$2O2Q!sH'Q1\f!#6s&X!sS/Q4XQ!{A$!sT1Ef3!$,N$4Y!sT1Y!$&4%!t&24!t&&Z!sT1ZQ!x9$!sT$>!s/%!s_-f1f2!sT%2Q1\f1!u,93!t%&[!sS/Q4[!u,94!u,&\!sT1\!u,95!t&&]!sT1]!u,+f6!u+'!#aVF!s+$yf0Q4>Q3e!$?V/!#?$-OO2S4^f7!s9+f1O!#AZ$5Q1A!#@r3!s^'4LO4!sC4\Q4^!u;$Q4P!sE,!#A_4\Q3e!sN&U!#</,!#=:$ei2z2H!#FE$z!s+1012zi2{2H0!s2${i2|3H3!#=l$|i2}1x!s1$}o").
Qed.

Lemma W4_norm : forall F x, s1 mod 32 = 0 -> 4096 <= s1 -> in_franges ((F + 32, 32) :: stk_out s1 Callee6a.AM_STK) x ->
  in_franges [(F + 32, 32); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x.
Proof.
  intros F x H32 H0 Hx. unfold stk_out, Callee6a.AM_STK in Hx. rewrite (nshz8 (s1 - 4096) 4096) in Hx by (nlia_k).
  rewrite !shadow_of_div in Hx. cbn [app in_franges] in *. change (2 ^ 3) with 8 in Hx. change (4096 / 8) with 512 in Hx.
  clear - Hx. lia.
Qed.

Local Ltac klia := nlia_k.
Local Ltac s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 H :=
  eapply (QS _ _ _ AG4 S4); [eapply (QS _ _ _ AG3 S3); [eapply (QS _ _ _ AG2 S2); [eapply (QS _ _ _ AG1 S1); [exact H|..]|..]|..]|..];
  lia.
Local Ltac c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 H :=
  eapply (QC _ _ _ AG4 S4); [eapply (QC _ _ _ AG3 S3); [eapply (QC _ _ _ AG2 S2); [eapply (QC _ _ _ AG1 S1); [exact H|..]|..]|..]|..];
  destruct Gpb; cbn; lia.

(** IT_SMRET -> +0x15c on the fake path: the setup (blk_SUf) and __asan_memset(count, 0, 32) *)
Lemma pre_fake : forall R1 m1 R2 m2 F FL,
  getr R1 8 = zw usp -> getr R1 9 = zw s1 -> getr R1 19 = zw pb -> getr R1 20 = zw SHB ->
  getr R1 21 = zw (S + 808) -> getr R1 22 = zw (S + 168 + 2 * lo) -> getr R1 24 = zw (Callee6i.cty6 ty) ->
  getr R1 25 = zw codes -> getr R1 3 = getr R 3 -> getr R1 4 = getr R 4 ->
  agree_out [(usp - ITSTK_a, ITSTK_a)] M m1 -> (forall x, M x <> None -> m1 x <> None) ->
  fcells s6a_segs (usp - 224) m1 (SAVEDi R) -> cell s6a_segs m1 (s1 + 88) 8 (S + 160) ->
  getr R2 10 = zw F -> getr R2 2 = zw s1 -> (forall r, reg_in r sm_clob = false -> getr R2 r = getr R1 r) ->
  agree_out (fake_out L ++ stk_out s1 SM_STK) m1 m2 -> fk_keep LB m1 m2 -> (forall x, m1 x <> None -> m2 x <> None) ->
  stk_shz0 s6a_segs m2 s1 SM_STK -> Mem.mem_inv s6a_segs m2 -> SA M ->
  NUMf usp s1 S (ABase.al_fake L) F FL -> ABase.ablk F (F + 256) -> AHEAPa L RNG st (FKB2 F :: LB) m2 ->
  shw s6a_segs m2 F 256 -> Mem.wr_at s6a_segs m2 F 256 -> cell s6a_segs m2 (F + 248) 8 FL ->
  (forall a, (F <= a < F + 256 \/ a = FL) -> ~ ABase.in_block LB a) -> Mem.wr_at s6a_segs m2 FL 1 ->
  exists R4 m4, mstepsF s6a_segs RNG (mkst R2 (zw IT_SMRET) m2 s6a_rom)
                               (mkst R4 ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m4 s6a_rom)
    /\ PF m4 R4 F FL.
Proof.
  intros R1 m1 R2 m2 F FL K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88
         J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0 NUM HFw HP2 SH2 WF2 CFL HAp WFL2.
  pose proof NUM as N. unfold NUMf in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & F0 & F64 & FP1 & FP2 & FL12 & _ & _ & _).
  assert (EIT : ITSTK_a = 4496) by reflexivity.
  assert (Hs1' : ATOP + 4096 <= s1 - 4096 /\ s1 + 224 <= 2 ^ 47 /\ s1 mod 32 = 0) by lia.
  assert (H9' : getr R2 9 = zw s1) by (rewrite (Jfr 9%bv) by reflexivity; exact K9).
  assert (H20' : getr R2 20 = zw SHB) by (rewrite (Jfr 20%bv) by reflexivity; exact K20).
  assert (FI : AddrA.img_hi <= F) by lia.
  pose proof (wr_at_mapped m2 F 256 WF2 FI) as MF2.
  assert (ESF : shadow_of F = F / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  assert (EN256 : Z.of_nat (nshz F 256) = 32) by (rewrite nshz8 by klia; reflexivity).
  assert (FD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; klia).
  assert (SH2' : Mem.wr_at s6a_segs m2 (F / 2 ^ 3 + 2147450880) 32) by (unfold shw in SH2; rewrite ESF, EN256 in SH2; exact SH2).
  pose proof (wr_at_mapped m2 _ 32 SH2' ltac:(lia_k)) as MSh2.
  assert (MS2 : forall x : word, usp - 4496 <= bv_unsigned x < usp -> m2 x <> None)
    by (intros x Hx; apply GR2, GR1, Gms; rewrite EIT; lia).
  (* the setup *)
  destruct (blk_SUf (s1:=s1) Hs1' R2 m2 F J2 H9' J10 H20' F0 F64 ltac:(lia_k)
              (fun x Hx => MF2 x ltac:(lia_k)) (fun x Hx => MSh2 x ltac:(lia_k)) (fun x Hx => MS2 x ltac:(lia_k))
              (win_in RNG _ _ s1 224 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia))
              (fk_in RNG L F 24 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia))
              (fk_sh RNG L F 20 FpK ltac:(unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia)
                 ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(lia_k)))
    as (R3 & m3 & Ms3 & A1 & A2 & A10 & A11 & A12 & A18 & A23 & A26 & A27 & Afr & AG3 & GR3 & C112 & Z32 & Z96).
  (* the ranges of the four steps *)
  pose proof (fun x (Hx : in_franges [(usp - ITSTK_a, ITSTK_a)] x) =>
                rngW1 usp s1 S (ABase.al_fake L) F FL pb x NUM ltac:(rewrite EIT in Hx; exact Hx)) as Q1.
  pose proof (fun x Hx => rngW2 usp s1 S (ABase.al_fake L) F FL pb x NUM (W2_norm x Hs132 ltac:(lia_k) Hx)) as Q2.
  pose proof (fun x Hx => rngW3 usp s1 S (ABase.al_fake L) F FL pb x NUM Hx) as Q3.
  (* SA through m3 *)
  assert (SA1 : SA m1) by (eapply SA_step; [exact SA0 | exact AG1 | intros x Hx; exact (proj1 (Q1 x Hx))]).
  assert (SA2 : SA m2) by (eapply SA_step; [exact SA1 | exact AG2 | intros x Hx; exact (proj1 (Q2 x Hx))]).
  assert (SA3 : SA m3) by (eapply SA_step; [exact SA2 | exact AG3 | intros x Hx; exact (proj1 (Q3 x Hx))]).
  (* the memset call *)
  assert (SZ3 : stk_shz0 s6a_segs m3 s1 Callee6a.AM_STK).
  { unfold stk_shz0, SM_STK in *. change Callee6a.AM_STK with 4096. eapply shz0_keep; [exact SZ2 | exact AG3 |].
    rewrite nshz8 by klia. rewrite shadow_of_div. intros x Hx. destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _).
    change (2 ^ 3) with 8. clear - P Hs1b Hs132 U47. klia. }
  assert (SHW3 : shw s6a_segs m3 F 256) by (unfold shw in *; eapply wr_at_grow; [exact SH2 | rewrite ESF; lia | exact GR3]).
  assert (RT3 : rt_cellsA m3) by exact (proj1 SA3).
  assert (MI3 : Mem.mem_inv s6a_segs m3) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA3)))))))).
  assert (RO : ret_ok (zw IT_MSRET)) by (apply ret_ok_even; unfold IT_MSRET; rewrite u_zw_small by lia; reflexivity).
  assert (MSP : 0 < 32 -> shz s6a_segs m3 (F + 32) 32 /\ Callee6a.asan_win m3 (F + 32) 32).
  { intros _. split; [apply shz0_shz; [lia | lia | exact Z32]|]. unfold Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in HFw; lia|].
    split; [lia|]. exists F, (F + 256). split; [klia|]. split; [klia|]. split; [lia|]. split; [lia|].
    replace (F + 256 - F) with 256 by lia. exact SHW3. }
  assert (MM3 : mapped m3 (F + 32) 32) by (intros x Hx; apply GR3, MF2; lia).
  assert (MW3 : mapped m3 (s1 - Callee6a.AM_STK) Callee6a.AM_STK)
    by (intros x Hx; unfold Callee6a.AM_STK in Hx; apply GR3, GR2, GR1, Gms; rewrite EIT; lia).
  assert (HL3 : HIGHMEM_LO <= s1 - Callee6a.AM_STK) by (unfold HIGHMEM_LO, Callee6a.AM_STK; lia).
  assert (DS3 : F + 32 + 32 <= s1 - Callee6a.AM_STK \/ s1 <= F + 32) by (left; unfold Callee6a.AM_STK; lia).
  (*      (           ): HMS's compound premises one per goal, HMo cleared in each *)
  pose proof (HMS RNG m3 R3 (F + 32) 0 32 (zw IT_MSRET) s1 ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) MM3 MSP RT3 MI3 HL3 ltac:(lia_k) SZ3 MW3 DS3 RO A1 A2 A10 A11 A12 FpI) as HMo.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (win_in RNG _ _ (s1 - Callee6a.AM_STK) Callee6a.AM_STK FpU ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia) ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (fk_in RNG L (F + 32) 32 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. intros _. refine (win_shad_of RNG _ _ (F + 32) 32 (fk_shwin RNG L FpK) _ _ _ _ _).
    - unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia.
    - pose proof (al_fake_mod L); Z.div_mod_to_equations; lia.
    - reflexivity.
    - pose proof (al_fake_mod L); Z.div_mod_to_equations; lia.
    - unfold AFake_iface.FAKESZ in *; Z.div_mod_to_equations; lia. }
  specialize (HMo HMp). clear HMp.
  destruct HMo as (R4 & m4 & Ms4 & B10 & B2 & Bfr & Bfill & AG4 & Bstk & GR4 & Bmi).
  pose proof (fun x Hx => rngW4 usp s1 S (ABase.al_fake L) F FL pb x NUM (W4_norm F x Hs132 ltac:(lia_k) Hx)) as Q4.
  assert (SA4 : SA m4) by (eapply SA_step; [exact SA3 | exact AG4 | intros x Hx; exact (proj1 (Q4 x Hx))]).
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Ms3|]. rewrite <- Epc15. exact Ms4. }
  (* registers *)
  assert (KK : forall k : reg, reg_in k Callee6a.asan_mem_clob = false -> reg_in k su_clob = false ->
                 reg_in k sm_clob = false -> getr R4 k = getr R1 k).
  { intros k E1 E2 E3. rewrite (Bfr k E1), (Afr k E2), (Jfr k E3). reflexivity. }
  (* the state's cells, untouched up to m4 *)
  assert (QS : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall P sd w n f, cells s6a_segs m P sd w n f -> S <= P -> P + sd * n <= S + 7176 -> Z.of_nat w <= sd ->
             cells s6a_segs m' P sd w n f).
  { intros F' m m' AG HF P sd w n f H H1 H2 H3. eapply cells_keep; [exact H | exact AG | | exact H3 | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (QC : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall a w v, cell s6a_segs m a w v -> S <= a -> a + Z.of_nat w <= S + 7176 -> cell s6a_segs m' a w v).
  { intros F' m m' AG HF a w v H H1 H2. eapply cell_keep; [exact H | exact AG | | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (S1 : forall x, in_franges [(usp - ITSTK_a, ITSTK_a)] x -> x < S \/ S + 7176 <= x) by (intros x Hx; exact (proj1 (proj2 (Q1 x Hx)))).
  assert (S2 : forall x, in_franges (fake_out L ++ stk_out s1 SM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q2 x Hx))))).
  assert (S3 : forall x, in_franges [(s1 + 112, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q3 x Hx))))).
  assert (S4 : forall x, in_franges ((F + 32, 32) :: stk_out s1 Callee6a.AM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q4 x Hx))))).
  assert (CL4 : cells s6a_segs m4 (S + 168) 2 2 320 (arr_get lens)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcl).
  assert (CW4 : cells s6a_segs m4 (S + 808) 2 2 288 (arr_get work)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcw).
  assert (CT4 : cells s6a_segs m4 (S + 1384) 4 4 1444 (arr_get tbl)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gct).
  assert (CN4 : cell s6a_segs m4 (S + 160) 8 (S + 1384 + 4 * nx)) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcn).
  assert (CP4 : cell s6a_segs m4 pb 4 bits) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcp).
  (* the frame slots *)
  assert (C88' : cell s6a_segs m4 (s1 + 88) 8 (S + 160)).
  { eapply cell_keep; [eapply cell_keep; [eapply cell_keep; [exact C88 | exact AG2 | | lia | lia] | exact AG3 | | lia | lia]
                      | exact AG4 | | lia | lia]; intros x Hx; cbn.
    - destruct (Q2 x Hx) as (_ & _ & _ & _ & _ & P). lia.
    - destruct (Q3 x Hx) as (_ & _ & _ & _ & _ & P & _). lia.
    - destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & P & _). lia. }
  assert (C112' : cell s6a_segs m4 (s1 + 112) 8 F).
  { eapply cell_keep; [exact C112 | exact AG4 | | lia | lia]. intros x Hx. cbn.
    destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & P & _). lia. }
  (* the count cells: memset's zeros *)
  assert (CC4 : cells s6a_segs m4 (F + 32) 2 2 16 (arr_get (itm_count_k lens lo 0))).
  { intros i Hi. rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec.
    apply (cells0_of_filled m4 (F + 32) 16); [replace (F + 32 + 2 * 16) with (F + 32 + 32) by lia; exact Bfill | lia | lia | lia | exact Hi]. }
  constructor.
  - (* KC *)
    unfold KCb. repeat split.
    + exact B2.
    + rewrite KK by reflexivity. exact K9.
    + rewrite KK by reflexivity. exact K19.
    + rewrite KK by reflexivity. exact K20.
    + rewrite KK by reflexivity. exact K21.
    + rewrite KK by reflexivity. exact K22.
    + rewrite (Bfr 23%bv) by reflexivity. exact A23.
    + rewrite KK by reflexivity. exact K24.
    + rewrite KK by reflexivity. exact K25.
    + rewrite (Bfr 27%bv) by reflexivity. exact A27.
  - rewrite KK by reflexivity. exact K8.
  - rewrite (Bfr 18%bv) by reflexivity. exact A18.
  - rewrite (Bfr 26%bv) by reflexivity. exact A26.
  - rewrite KK by reflexivity. exact K3.
  - rewrite KK by reflexivity. exact K4.
  - (* itb *)
    pose proof S_win as (SW1 & SW2 & SW3).
    assert (ES : shadow_of (F + 32) = F / 2 ^ 3 + 2147450884 /\ shadow_of (F + 96) = F / 2 ^ 3 + 2147450892).
    { rewrite !shadow_of_div. change (2 ^ 3) with 8. clear - F64 F0. split; klia. }
    constructor.
    + clear - S0 S16 SU U47. lia.
    + clear - F0 F64 FP2 AA HAT. klia.
    + clear - Hs1b Hs132 U47 U0 HAT. lia.
    + exact Gpb.
    + exact Glo.
    + clear - NUM. unfold NUMf in NUM. lia.
    + lia.
    + lia.
    + exact GaS.
    + unfold amem_rng, SHB, HIGHMEM_LO. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in HFw. lia.
    + unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite EIT in Gak. lia.
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA4))))))).
    + eapply shz0_keep; [exact Z32 | exact AG4 |]. rewrite (proj1 ES), nshz8 by klia. intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & P & _). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + eapply shz0_keep; [exact Z96 | exact AG4 |]. rewrite (proj2 ES), nshz8 by klia. intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + intros x Hx. apply GR4, GR3, GR2, GR1, GmS, Hx.
    + intros x Hx. apply GR4, GR3, MF2. lia.
    + intros x Hx. apply GR4, GR3, GR2, GR1, Gms. rewrite EIT. lia.
    + exact CL4.
    + exact Gbl.
    + exact GL15.
  - (* IM *)
    unfold ITMEM. split; [apply agree_out_refl|]. split; [intros x Hx; exact Hx|].
    split; [exact CW4|]. split; [exact Glw|]. split; [exact Gbw|].
    split; [exact CT4|]. split; [exact Glt|]. split; [exact Gbt|].
    split; [exact CC4|]. split; [apply itm_count_k_len|].
    split; [intros i Hi; rewrite itm_count_k_0 by lia; rewrite it_zero_count_spec; lia|].
    split; [exact CN4|]. split; [exact CP4|].
    unfold SV0. apply fcells_cons; [exact C88'|]. apply fcells_cons; [exact C112'|]. apply fcells_nil.
  - exact SA4.
  - (* the save area *)
    eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
      [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
         [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact SV1 | exact AG2 | | | lia | lia]
         | exact AG3 | | | lia | lia]
      | exact AG4 | | | lia | lia].
    all: try (intros e He; pose proof (SAVEDi_rng R e He) as Hr; destruct e as [[o w] v]; cbv beta iota in *; split; lia).
    + intros x Hx. exact (proj1 (proj2 (Q2 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q3 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q4 x Hx))).
  - (* the heap *)
    eapply heap_step; [eapply heap_step; [exact HP2 | exact AG3 | exact GR3 |] | exact AG4 | exact GR4 |].
    + constructor; [|constructor; [|constructor; [|constructor] ] ]; cbn [fst snd].
      * apply acr_app; lia.
      * eapply acr_fake; [left; reflexivity | lia | lia].
      * rewrite <- ESF. eapply acr_fake_shadow; [left; reflexivity | klia | lia | lia].
    + unfold stk_out. constructor; [|constructor; [|constructor; [|constructor] ] ]; cbn [fst snd].
      * eapply acr_fake; [left; reflexivity | lia | lia].
      * apply acr_app; unfold Callee6a.AM_STK; lia.
      * rewrite (nshz8 (s1 - Callee6a.AM_STK) Callee6a.AM_STK) by (unfold Callee6a.AM_STK; klia).
        apply acr_app_shadow; unfold Callee6a.AM_STK; [lia | klia | change (4096 / 8) with 512; lia].
  - (* the post's write set *)
    eapply agree_out_trans; [eapply agree_out_trans; [eapply agree_out_trans; [|] |] |].
    + eapply agree_out_weaken; [exact AG1 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q1 x Hx))))].
    + eapply agree_out_weaken; [exact AG2 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q2 x Hx)))))].
    + eapply agree_out_weaken; [exact AG3 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q3 x Hx)))))].
    + eapply agree_out_weaken; [exact AG4 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q4 x Hx)))))].
  - (* fk_keep_out *)
    eapply fk_out_trans; [eapply fk_out_trans; [eapply fk_out_trans; [|] |] |].
    + eapply fk_out_agree; [exact AG1|]. intros x _ Hx _. cbn [in_franges] in Hx. apply not_lbkeep_hi; [exact Glb | lia].
    + apply fk_out_keep. exact FK2.
    + eapply fk_out_agree; [exact AG3|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * eapply not_lbkeep_win; [exact Glb | exact HFw | lia | apply HAp; lia].
      * eapply not_lbkeep_win_shadow; [exact Glb | exact HFw | klia | lia | intros a Ha; apply HAp; left; exact Ha | rewrite ESF; change (256 / 8) with 32; lia].
    + eapply fk_out_agree; [exact AG4|]. intros x _ Hx _. apply W4_norm in Hx; [|exact Hs132|lia]. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      * eapply not_lbkeep_win; [exact Glb | exact HFw | lia | apply HAp; lia].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply (not_lbkeep_stkshadow x (s1 - 4096)); [exact Glb | lia | klia | klia].
  - intros x Hx. apply GR4, GR3, GR2, GR1, Hx.
  - (* the stack window's shadow *)
    assert (PA : shz0 s6a_segs m4 (usp - 4496) (s1 - 4096 - (usp - 4496))).
    { assert (PA0 : shz0 s6a_segs M (usp - 4496) (s1 - 4096 - (usp - 4496))).
      { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
        apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4496) 4496); [lia | lia | lia | lia | lia | exact Gzk]. }
      assert (EA : shadow_of (usp - 4496) = (usp - 4496) / 8 + 2147450880
                   /\ Z.of_nat (nshz (usp - 4496) (s1 - 4096 - (usp - 4496))) = (s1 - 4096 - (usp - 4496)) / 8).
      { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | apply nshz8; klia]. }
      eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact PA0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
        rewrite (proj1 EA), (proj2 EA); intros x Hx.
      - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia. }
    assert (PC : shz0 s6a_segs m4 s1 (usp - s1)).
    { assert (PC0 : shz0 s6a_segs M s1 (usp - s1)).
      { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
        apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4496) 4496); [lia | lia | lia | lia | lia | exact Gzk]. }
      assert (EC : shadow_of s1 = s1 / 8 + 2147450880 /\ Z.of_nat (nshz s1 (usp - s1)) = (usp - s1) / 8).
      { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | apply nshz8; klia]. }
      eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact PC0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
        rewrite (proj1 EC), (proj2 EC); intros x Hx.
      - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia. }
    assert (PB : shz0 s6a_segs m4 (s1 - 4096) 4096) by (unfold stk_shz0, Callee6a.AM_STK in Bstk; exact Bstk).
    unfold stk_shz0. rewrite EIT.
    assert (E1 : shz0 s6a_segs m4 (usp - 4496) (s1 - 4096 - (usp - 4496) + 4096)).
    { apply ShadowKitA.shz0_app; [lia | lia | lia | klia | klia | lia | exact PA |].
      replace (usp - 4496 + (s1 - 4096 - (usp - 4496))) with (s1 - 4096) by lia. exact PB. }
    replace 4496 with (s1 - 4096 - (usp - 4496) + 4096 + (usp - s1)) at 2 by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | klia | klia | lia | exact E1 |].
    replace (usp - 4496 + (s1 - 4096 - (usp - 4496) + 4096)) with s1 by lia. exact PC.
  - exact NUM.
  - exact HFw.
  - exact HAp.
  - (* the flag's address *)
    eapply cell_keep; [eapply cell_keep; [exact CFL | exact AG3 | | lia | lia] | exact AG4 | | lia | lia]; intros x Hx; cbn.
    + destruct (Q3 x Hx) as (_ & _ & _ & _ & _ & _ & P). lia.
    + destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & P & _). lia.
  - eapply wr_at_grow; [eapply wr_at_grow; [exact WFL2 | lia | exact GR3] | lia | exact GR4].
  - eapply wr_at_grow; [eapply wr_at_grow; [exact WF2 | lia | exact GR3] | lia | exact GR4].
  - unfold shw in *. eapply wr_at_grow; [exact SHW3 | rewrite ESF; lia | exact GR4].
Qed.

Local Notation rr := (inflate_table ty lens lo codes tbl nx bits work).

(** itable_run6a r3's post *)
Definition POST3 (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
  getr R' 10 = zw (Callee6i.it_ret rr) /\ (Callee6i.it_ret rr = 0 \/ Callee6i.it_ret rr = 1 \/ Callee6i.it_ret rr = -1)
  /\ getr R' 2 = zw usp
  /\ (forall rg : reg, reg_in rg it_clob_a = false -> getr R' rg = getr R rg)
  /\ cells s6a_segs M' (S + 168) 2 2 320 (arr_get lens)
  /\ cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (Callee6i.it_tbl rr))
  /\ cells s6a_segs M' (S + 808) 2 2 288 (arr_get (Callee6i.it_work rr))
  /\ cell s6a_segs M' (S + 160) 8 (S + 1384 + 4 * Callee6i.it_table rr) /\ cell s6a_segs M' pb 4 (Callee6i.it_bits rr)
  /\ arr_len (Callee6i.it_tbl rr) = 1444 /\ arr_len (Callee6i.it_work rr) = 288
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (Callee6i.it_tbl rr) i < 2 ^ 32)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (Callee6i.it_work rr) i < 65536)
  /\ (Callee6i.it_ret rr = 0 -> 1 <= Callee6i.it_bits rr <= 15 /\ nx + 2 <= Callee6i.it_table rr <= nx + InftreesCoverage.it_room ty)
  /\ (forall x : word, M x <> None -> M' x <> None)
  /\ agree_out (fake_out L ++ stk_out usp ITSTK_a ++ [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)]) M M'
  /\ fk_keep_out [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] LB M M'
  /\ AHEAPa L RNG st LB M' /\ rt_cellsA M'
  /\ Mem.mem_inv s6a_segs M'
  /\ shz0 s6a_segs M' S 7176 /\ stk_shz0 s6a_segs M' usp ITSTK_a /\ stk_shw s6a_segs M' usp ITSTK_a
  /\ shz s6a_segs M' AddrA.d_inflate_table__lbase 62 /\ shz s6a_segs M' AddrA.d_inflate_table__lext 62 /\ shz0 s6a_segs M' AddrA.d_inflate_table__dbase 64
  /\ shz0 s6a_segs M' AddrA.d_inflate_table__dext 64.

(* the model's facts at a 0 return *)
Lemma ret0_facts : Callee6i.it_ret rr = 0 ->
  1 <= Callee6i.it_bits rr <= 15 /\ nx + 2 <= Callee6i.it_table rr <= nx + InftreesCoverage.it_room ty.
Proof.
  intros H0. destruct Glo as (L0 & L1 & L2).
  destruct (ItCovIface.it_shape ty lens lo codes tbl nx bits work L2
              ltac:(intros s Hs; split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia])
              GtyC GtyD Gbits (proj1 Gnx) ltac:(rewrite Glt; exact (proj2 Gnx)) ltac:(rewrite Glw; lia) H0)
    as (B1 & _ & B2 & _).
  unfold Callee6i.it_bits, Callee6i.it_table. split; [exact B1|].
  pose proof (Z.pow_le_mono_r 2 1 (snd (fst rr)) ltac:(lia_k) ltac:(lia_k)). change (2 ^ 1) with 2 in *. lia.
Qed.

(** +0xab8 -> ret on the fake path, then the post *)
Lemma post_fake : forall R4 m4 F FL R5 m5,
  PF m4 R4 F FL -> FL = AFake_iface.fflag L 2 F ->
  BPOST (M0:=m4) (S:=S) (pb:=pb) (F:=F) (s1:=s1) (spb:=s1) rr (getr R4 8) (getr R4 18) (getr R4 26) (getr R4 3) (getr R4 4)
    R5 m5 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R5 ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m5 s6a_rom) (mkst R' ra M' s6a_rom)
    /\ POST3 R' M'.
Proof.
  (*      (           ): the old proof used the Section hypothesis GSf (in its whole-context nlia); keep it in
     the proof term so this lemma's arity stays the old one *)
  pose proof GSf as GSf_keep; clear GSf_keep.
  intros R4 m4 F FL R5 m5 [P_KC P8 P18 P26 P3 P4 P_B P_IM P_SA P_sv P_heap P_ag P_fk P_gr P_stk NUM P_Fw P_apart P_cfl P_wfl P_wF P_shw]
         EFL (B10 & (cnt & SV & IM5 & SVin5) & B8 & B18 & B26 & B27 & B2 & B3 & B4).
  pose proof NUM as N. unfold NUMf in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & F0 & F64 & FP1 & FP2 & FL12 & _ & _ & _).
  assert (EIT : ITSTK_a = 4496) by reflexivity.
  assert (Gpb' : S + 136 <= pb <= S + 140) by (destruct Gpb; lia).
  destruct IM5 as (AG5 & GR5 & CW5 & LW5 & BW5 & CT5 & LT5 & BT5 & _ & _ & _ & CN5 & CB5 & _).
  pose proof (fun x Hx => rngW5 usp s1 S (ABase.al_fake L) F FL pb x NUM Gpb' Hx) as Q5.
  assert (SA5 : SA m5) by (eapply SA_step; [exact P_SA | exact AG5 | intros x Hx; exact (proj1 (Q5 x Hx))]).
  assert (ESF : shadow_of F = F / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  assert (EN256 : Z.of_nat (nshz F 256) = 32) by (rewrite nshz8 by klia; reflexivity).
  (* the return path *)
  assert (Husp : ATOP + 4096 <= usp - 4496 /\ usp <= 2 ^ 47 /\ usp mod 16 = 0) by lia.
  assert (W8 : getr R5 8 = zw usp) by (rewrite B8; exact P8).
  assert (W18 : getr R5 18 = zw F) by (rewrite B18; exact P18).
  assert (W26 : getr R5 26 = zw (F / 2 ^ 3 + 2147450880)) by (rewrite B26; exact P26).
  assert (Fw : F + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= F) by (unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in P_Fw; lia).
  assert (SV5 : fcells s6a_segs (usp - 224) m5 (SAVEDi R)).
  { eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact P_sv | exact AG5 | | | lia | lia].
    - intros e He. pose proof (SAVEDi_rng R e He) as Hr. destruct e as [[o w] v]. cbv beta iota in *. split; lia.
    - intros x Hx. exact (proj1 (proj2 (Q5 x Hx))). }
  assert (CF5 : cell s6a_segs m5 (F + 248) 8 FL).
  { eapply cell_keep; [exact P_cfl | exact AG5 | | lia | lia]. intros x Hx. cbn.
    destruct (Q5 x Hx) as (_ & _ & _ & _ & P & _). lia. }
  pose proof (wr_at_mapped m4 F 256 P_wF ltac:(lia_k)) as MF4.
  assert (SH4 : Mem.wr_at s6a_segs m4 (F / 2 ^ 3 + 2147450880) 32) by (unfold shw in P_shw; rewrite ESF, EN256 in P_shw; exact P_shw).
  assert (FD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; klia).
  pose proof (wr_at_mapped m4 _ 32 SH4 ltac:(lia_k)) as MSh4.
  pose proof (wr_at_mapped m4 FL 1 P_wfl ltac:(lia_k)) as MFL4.
  destruct (blk_EPf (usp:=usp) (regs0:=R) (ra:=ra) Husp G1 GRET R5 m5 F FL W8 W18 W26 B27 F0 F64 ltac:(lia_k) Fw ltac:(lia_k)
              SV5 CF5 (fun x Hx => GR5 x (MF4 x ltac:(lia_k))) (fun x Hx => GR5 x (MSh4 x ltac:(lia_k)))
              (fun x Hx => GR5 x (MFL4 x ltac:(lia_k)))
              ltac:(change 4496 with ITSTK_a; exact FpU)
              (fk_in RNG L F 256 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia))
              (fk_sh RNG L F 32 FpK ltac:(unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia)
                 ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(lia_k))
              (fk_in RNG L FL 1 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia)))
    as (R6 & m6 & Ms6 & E2 & Ekept & Efr & AG6 & GR6 & FLz).
  pose proof (fun x Hx => rngW6 usp s1 S (ABase.al_fake L) F FL pb x NUM Hx) as Q6.
  assert (SA6 : SA m6) by (eapply SA_step; [exact SA5 | exact AG6 | intros x Hx; exact (proj1 (Q6 x Hx))]).
  destruct SA6 as (RT6 & _ & T1 & T2 & T3 & T4 & ZS6 & CL6 & MI6).
  exists R6, m6. split; [exact Ms6|].
  assert (S6 : forall x, in_franges [(F, 8); (F / 2 ^ 3 + 2147450880, 32); (FL, 1)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q6 x Hx))))).
  unfold POST3.
  split; [rewrite (Efr 10%bv) by reflexivity; exact B10|].
  split; [apply it_ret_cases|].
  split; [exact E2|].
  split.
  { apply (CalleeKits6_free.frame_of_keeps [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv it_clob_a R R6);
      [| vm_compute; reflexivity].
    intros k Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|[<-|Hk] ] ].
    - rewrite E2. symmetry. exact G2.
    - rewrite (Efr 3%bv) by reflexivity. rewrite B3. exact P3.
    - rewrite (Efr 4%bv) by reflexivity. rewrite B4. exact P4.
    - apply Ekept. unfold ep_kept. cbn [In]. first [ solve [ clear - Hk; tauto ] | tauto ]. }
  split; [exact CL6|].
  split; [eapply cells_keep; [exact CT5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cells_keep; [exact CW5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cell_keep; [exact CN5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [eapply cell_keep; [exact CB5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [exact LT5|]. split; [exact LW5|]. split; [exact BT5|]. split; [exact BW5|].
  split; [exact ret0_facts|].
  split; [intros x Hx; apply GR6, GR5, P_gr, Hx|].
  split.
  { fold areas3. fold FO3. eapply agree_out_trans; [eapply agree_out_trans; [exact P_ag|] |].
    - eapply agree_out_weaken; [exact AG5 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q5 x Hx))))].
    - eapply agree_out_weaken; [exact AG6 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q6 x Hx)))))]. }
  split.
  { fold areas3. eapply fk_out_trans; [eapply fk_out_trans; [exact P_fk|] |].
    - eapply fk_out_agree; [exact AG5|]. intros x _ Hx NW. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[] ] ] ] ] ] ] ];
        try (exfalso; apply NW; unfold areas3; cbn [in_franges]; lia).
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + apply not_lbkeep_hi; [exact Glb | lia].
    - eapply fk_out_agree; [exact AG6|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + eapply not_lbkeep_win_shadow; [exact Glb | exact P_Fw | klia | lia | intros a Ha; apply P_apart; left; exact Ha
                                      | rewrite ESF; change (256 / 8) with 32; lia].
      + eapply not_lbkeep_win; [exact Glb | exact Gfk | unfold AFake_iface.FAKESZ; lia | apply P_apart; right; lia]. }
  split.
  { (* the heap: the body's writes, then the frame's release *)
    destruct GSb as (b & Hb & Hb1 & Hb2).
    assert (H5 : AHEAPa L RNG st (FKB2 F :: LB) m5).
    { eapply heap_step; [exact P_heap | exact AG5 | exact GR5 |]. unfold ITW.
      rewrite Forall_forall. intros p Hp. cbn [In] in Hp.
      repeat (destruct Hp as [<-|Hp]; [cbn [fst snd];
                first [ eapply acr_block; [right; exact Hb | lia | lia]
                      | eapply acr_fake; [left; reflexivity | lia | lia]
                      | apply acr_app; lia ] |]).
      destruct Hp. }
    eapply HFR; [exact H5 | | exact GR6 | rewrite <- EFL; exact FLz].
    eapply agree_out_weaken; [exact AG6|]. intros x Hx. cbn [in_franges] in *.
    rewrite <- EFL, ESF. change (AFake_iface.fk_fsize 2) with 256. change (256 / 8) with 32. lia. }
  split; [exact RT6|]. split; [exact MI6|]. split; [exact ZS6|].
  split.
  { unfold stk_shz0 in *. eapply shz0_keep; [eapply shz0_keep; [exact P_stk | exact AG5 |] | exact AG6 |];
      rewrite EIT, shadow_of_div, nshz8 by klia; change (2 ^ 3) with 8; change (4496 / 8) with 562; intros x Hx.
    - destruct (Q5 x Hx) as (_ & _ & _ & P & _). clear - P U16. klia.
    - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P U16. klia. }
  split.
  { unfold stk_shw, shw in *. eapply wr_at_grow; [exact Gwk | rewrite EIT, shadow_of_div; change (2 ^ 3) with 8; klia |].
    intros x Hx. apply GR6, GR5, P_gr, Hx. }
  split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. exact T4.
Qed.

(** the real-stack path at +0x15c (stack_malloc returned 0; the frame is s1 - 160) *)
Record PR (m4 : word -> option byte) (R4 : bvmap 5 word) : Prop := MkPR {
  pr_KC : KCb (s1 - 160) s1 pb S lo codes (s1 - 160) (Callee6i.cty6 ty) R4;
  pr_r8 : getr R4 8 = zw usp;
  pr_r18 : getr R4 18 = zw 0;
  pr_r26 : getr R4 26 = zw ((s1 - 160) / 2 ^ 3 + 2147450880);
  pr_r3 : getr R4 3 = getr R 3;
  pr_r4 : getr R4 4 = getr R 4;
  pr_B : itb m4 S lo codes pb (s1 - 160) s1 lens;
  pr_IM : ITMEM m4 S pb (s1 - 160) s1 32768 m4 (itm_count_k lens lo 0) work tbl (S + 1384 + 4 * nx) bits (SV0 S (s1 - 160));
  pr_SA : SA m4;
  pr_sv : fcells s6a_segs (usp - 224) m4 (SAVEDi R);
  pr_heap : AHEAPa L RNG st LB m4;
  pr_ag : agree_out FO3 M m4;
  pr_fk : fk_keep_out areas3 LB M m4;
  pr_gr : forall x, M x <> None -> m4 x <> None;
  pr_stkA : shz0 s6a_segs m4 (usp - 4496) (s1 - 160 - (usp - 4496));
  pr_stkC : shz0 s6a_segs m4 s1 (usp - s1);
  pr_num : NUMr usp s1 S (ABase.al_fake L)
}.

Lemma NUMr_of : NUMr usp s1 S (ABase.al_fake L).
Proof.
  pose proof (it_s1_range usp Gu16 ltac:(pose proof (@ATOP_range rc); unfold ATOP_MIN, ITSTK_a, ITFR_a, Callee6a.AM_STK in *; lia))
    as [E1 E2].
  pose proof usp47. pose proof S_win as (W1 & W2 & W3). pose proof fake_win as (V1 & V2 & V3).
  pose proof (@ATOP_range rc) as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  unfold NUMr. unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  repeat split; try lia.
Qed.

Lemma pre_real : forall R1 m1 R2 m2,
  getr R1 8 = zw usp -> getr R1 9 = zw s1 -> getr R1 19 = zw pb -> getr R1 20 = zw SHB ->
  getr R1 21 = zw (S + 808) -> getr R1 22 = zw (S + 168 + 2 * lo) -> getr R1 24 = zw (Callee6i.cty6 ty) ->
  getr R1 25 = zw codes -> getr R1 3 = getr R 3 -> getr R1 4 = getr R 4 ->
  agree_out [(usp - ITSTK_a, ITSTK_a)] M m1 -> (forall x, M x <> None -> m1 x <> None) ->
  fcells s6a_segs (usp - 224) m1 (SAVEDi R) -> cell s6a_segs m1 (s1 + 88) 8 (S + 160) ->
  getr R2 10 = zw 0 -> getr R2 2 = zw s1 -> (forall r, reg_in r sm_clob = false -> getr R2 r = getr R1 r) ->
  agree_out (fake_out L ++ stk_out s1 SM_STK) m1 m2 -> fk_keep LB m1 m2 -> (forall x, m1 x <> None -> m2 x <> None) ->
  stk_shz0 s6a_segs m2 s1 SM_STK -> Mem.mem_inv s6a_segs m2 -> SA M -> AHEAPa L RNG st LB m2 ->
  exists R4 m4, mstepsF s6a_segs RNG (mkst R2 (zw IT_SMRET) m2 s6a_rom)
                               (mkst R4 ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m4 s6a_rom)
    /\ PR m4 R4.
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_26 ()) [] "#COvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g00i;g00igS10g00J9S11g0038S12g003]S13O1O1S14O1S15g00jES16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g00jhQ!ss&8!sa%?O1S1@pB1000S1AQ1>Q1Ag000NS1B!sZ%kJS1Cf3g00lKS1DQ!td$2ZS1E!sl$S1Fg00lnS1Gg00mJS1HQ15Q1FO2dO3O2g00mmS1Ip,3uspO1O3Q!t$$Q1Cf4Q!sv$Q1EQ11Q!u>%JO1S1KQ1GQ!so&K!so$S1LO2Q1Ig001HS1M!su+1S1N!sz/5!sz1!su$OO1S1P!sz-P!tk&Q1Ip,2pb!te16!si-!w/%!wT$QO1S1RO1S1S!sq-S!tm&T!tm'o1S1U!sw17!tb1!so$VO1S1W!so-W!tb,g00EnS1Xp,1S!tT-2!sd$!s++!s/%!xr&YO1S1ZO1S1[O1!s$,S1\O2S1]O1S1^!ta/8!uZ11!uZ&_O1S1`O1S1a!ti-a!ti,Q1XQ!tg7V!t@,bO2S1cg00FKS1d!sM'!tv&ep,2loO2O2O1S1f!ta/9!ta1!uC$gO1S1h!tY-h!vD/10=S1ip,2ty!t+%j!sv/:!sv-[O1S1k!sn-k!xp/5codes!wz1;!wz1!u5&l!si-l!xh&mO2Q1Cp,1RQ1mO2!sk/<!sk-!{D$n!sf-n!sf&o!sf-oO2O3g011GS1pg00=\S1qg006aS1rg0!}\$sQ1sO2S1tg00><S1uQ!s9$g00=?S1v!|$%g00K;S1wO2S1xQ1wO4g00C8S1yQ1tO1S1zO3S1{p,1Mf<O3!~I%EUS1|!u4$@!s?$0O1g00VDS1}Q!#31$~O3O1S20Q!sN'f?f1O1Q!s?'1!#3Q$i201xpB1120g012NS22g013RS23Q!tp'!yV1!{6+!w2+24O1S25!yl&26O1S27O1S28O2S29f>g014fS2:p,1RO1O4g016:S2;Q23f?!zf$!#3+'!t:-`O1S2<O1S2=O1S2>O2S2?g00^NS2@Q!s%7g00^mS2A!tV%BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2H!|'8RO1S2I!sf%JO1S2KO2S2LO5!y@,?!y@-QO1S2M!y@,2M!y@%2N!~|'4BS2O!zn1@!sg'e!yy-e!s_&PO2Q!#5}$6Q15O1S2QQ1Bg00X]S2Rg017<S2Sf0g018CS2TO2g019VS2U!t1/Cf1O2S2VQ1CfE!s2%WO3!x`'11r!x`$1Q!zx$6DQ!z`$7Ap,1L!y_$8US2!w\/g009dS2YO2O3S2ZfCfA!{c$:6p,2LBfDfB!zX$!z',Ff0!z'+!s<,E!zA-!t\%!z9+;IS2[Q23fD!x|/2Y!yD$<YS2\Q23fEO2S2]g01=\S2^p,1MO1p,6AHEAPap,1Lp,3RNGp,2st!ti%GO5g01?5g01@Sp,2rc!{;'!t4+p,1Sg00>\S2_!uy%O5S2`f0Q2`g00GkS2aQ2ag004`S2b!{u7!s%Y1!s%:!sA>!s%-!},%cO1S2dO1S2e!}7'fO!#9N-2g!s1,h!s@/!s$QS2ig01AfS2j!vd$O!yl$kQ2bQ!s8+!v8~!v8&1Q2gO1S2l!u#E!s$AS2mO2S2nO2S2oQ2aQ2bQ1X!uA>1!ti19O1S2pO1S2q!t%5rO2!yr&2S2s!t+%!#8;'J^S2t!~[$E!ss'_O1S2uO1S2vO1S2wO2S2xO2S2yQ2a!|I$sg000hS2z!#78,!tQ${O2S2|Q2OO3S2}!t9$!uB%!#7b9!yF%~O1S30O1S3!u$%32O2S33!{z-O2S34!so$!}C-9O2S35O2S36!tg+Q2z!#7e2:O1S37O2S38!tg%39!|M%GOS3:Q2Op,1SO2S3;!sl/p,1SQ!uF$3<!s]&=!w_+!#B>927!w?03>O2S3?!#:W<!x328O1S3@!sc'!#9,$3B!su,CO2S3DO2S3E!tX'!{GM!}~2gO1S3FO1!s$ES3G!v?'H!tE&3?Q!},/3I!s>'GQ!#4a'2S3J!{/-!s=&!u$L!v9/2Q2=O!txHKO2S3L!tk1M!x[%haS3N!u3&!tSJ!#4N>S3OO2Q!#6|V1!s%R!sk8;O1S3P!tW%Q!t`'RO1S3S!u&=!s$IS3T!x^%O2S3UQ2aQ!vV&LQ!uj'3T!xV-O2S3V!sJ'?!s?-!s[%!sr,WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eg01BkS3fQ1>Q1>Q3fQ1AQ1A!xT$1CES3gQ23!#<f$g01DMS3hp,2fxfN!#Iq$ENS3iO1fMg01FcS3jO5Q!sI'1Q1DQ1<!~9611!x-7!s5+VO1S3k!vwClQ1GO3S3mf0Q3jO5S3nO4g01H6S3of0f!zn$pO2i222m4pB0122O2i232R!s4%3O2f0Q2oQ3e!|j$sQ3dQ!v%7Q!u|-!uT+RQ1IQ!ur$Q!tM$Q3nO4Q3pO2!t9'!t3/!t&$2aQ2yQ3c!t3MV!t3+U!t3F!t&$2aQ2}Q3b!t3MZ!t3+Y!t3F!t&$2aQ36Q3a!t3M^!t3+]!t3E!t&%2aQ39Q3`!t3Mb!t3+a!t3F!t&$2aQ3;Q3_!t3Mf!t3+e!t3F!t&$2aQ3=Q3^!t3Mj!t3+i!t3F!t&$2aQ3EQ3]!t3Mn!t3+m!t3F!t&$2aQ3HQ3\!t3Mr!t3+q!t3F!t&$2aQ3IQ3[!t3Mv!t3+u!t3F!t&$2aQ3JQ3Z!t3Mz!t3+y!t3F!t&$2aQ3MQ3Y!t3M~!t3+}!t3F!t&$2aQ3UQ3X!t3Lp+01C!t6'p+01B!t9F!t0$2aQ3VQ3W!t9PG!t9/F!t9FVQ3Wg01IQ!#Cp$p,4Gu16p-0!#YY$Q1qg00N2S3qg00_LS3rg00[TS3!#Yw%]eS3tQ1sQ2BO2S3uQ!s?$Q!s:&@Q2A!#@[$v!s9'AO2S3wO3S3xO3S3yg00`8S3zO2Q1yQ3qO1O3S3{g00N^S3|!s8$g00`dS3}!tA%aBS3~Q1sO1f1g00O>S40Q1sf2O2S41O4S42g00O\S43!sL$g00P:S44g00P^S45!s;'QIS46g00QhS47Q47g00RHS48g00RhS49Q!sQ&Q46Q!sG$Q!sB$SLS4:!tX%bkS4;!s1%UAS4<!vO$!#Zm%2S4=g00T7S4>!uo$rO2S4?O3S4@g00TZS4AQ!sY&3O2S4BO4g00UdS4CO7S4DQ1}Q47O1Q44!tX:d1S4E!sB7Q!u39Q!u-$Q!t^&iO2S4FQ4AQ4=O4Q!tD%Gg00h=S4H!sf7f4O6S4IO7S4J!tl,!t9FOO2S4KQ4Ag00VfS4L!sB$B!sE'8O2S4MO3S4N!tW&O8O8g00WI!t&,!sK$Og00Wkf0f2g00LQS4PQ2Rg00Y=S4QO2Q1B!s6&]f0f2O2Q4QO3dg00ZI!tW%f1O3O4S4Ri244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|I$7i284__x!|W%8i294__p!sB%9!|I,2bQ1Xf1!xh&Sf0O2S4TQ!#Jy$2i!zn%Uf!xk$V!s:$OQ1vf2!v/&WO2!#Zy'!#[#&7!s+$8!s+$9f0Q2n!#JQ+!}w%fffjO5i2:7__arith!u6$:!t,+!#SE&1JiO2O2eO3Q2aQ3N!#PM%!#Q\03S4X!s?533O3S4YO2S4ZQ39O2Q2aQ!s1$!#4YOL!#4Y-K!#4YD!t0%4PQ1sQ3C!x[%1sQ1wQ3CO3!w:&!#4c&Q3qQ3rQ!#4T&\=S4[!s1&f!#4g%G!}^+\!#4J&CO2S4]O3S4^Q3wO3Q3zO2S4_!sw2!sU'DO2S4`!s:'u!sY$!s[+a!s[3!tO$Q4\Q4`O3S4bQ3x!sS+c!sS&!s/,!se'4_!#5m,4dO3!s$'Q!#5r%Q3}!tM$!s+-!#5e$4O2S4ef4Q!#6'%O4S4ff2!s5,f1!sP&!z@$gO4Q!#6/%!#3x<g5S4h!#3xU!#5=$2!w8+ig00bDS4jQ!~j&!sG%!{^$kQ4MO3!~g&!s~BiQ!si,k!#3U%3!|f$l!si+O7!#6HA!t2B=!t2$K!#5y'm!suakQ4Ag01L>S4nQ!#5y'1eO2S4oQ10Q2v!xZ%p!uy'!t=`;Q!#6i%?O3S4qQ4AQ4k!t$4E!t$_!u7%EQ3RO1S4rO2S4sO3S4t!t;$L!wo'!s:$u!ve+v!tD_i!y:$!t-$!vE+4mO7!#90$O8O8Q4OQ4R!#8+$!#7x$!#7o$!#7g$!#7_&;4__x3!s4$;i2<4__x!#Qf$!zN%!s%'!#5u&f1Q1vf3!#7G%w!#m@%!s=+!z8%x!#vc$!s?$3!#_g$4yQ2bf5Q2xO2S4z!#8h%3!#8h%{f6!#6B$!s=%4Q4rO2Q1vf5!s0$S4|!sE/5!tL&}!st$!t6&6!t6&~O2!#9+3!#98<;!s+$<f0!#`t%38!#8N/!#9O&f3f\fhflO8!#9B&!#fd4!tw$50Q1v!si/!s<%1O2S5!u8,!t208O2S53!v7%54Q39O2S55O2g01LaS56!#q>$p+01Q!#rL&K!#W2$57O2!sD$BQ1=f0Q1NO3i2=1b!x-$=S58!#9[%!sd$OQ57O2f|Q57Q4PQ2RQ2UO2S59O2O6!#rN'!sP%!$&V$NO3Q!tN/R!tN'S!tN&:!tN2IQ!$%;$!tN';!#:v$!sd%PQ5:O2f}Q5:Q!tC6PQ!$&+%!sj&Q1!#f1&3Dg01M?S5<Q1<f0O2S5=O2Q3:Q5=!ve&2O2S5>f}f!#Ik$f1p,3Gmsf1!u6$sQ3CQ1!#j[%!#>?'!sp%?Q!s}%!sh$@!s}&@Q1XQ5?!sH%AO2O2i2>1z!uM$>!{z'!#:1$!#9z141f1!#9d,5B!#9GA!~`Y!#Dk03CO2S5CO3S5D!~n$i!#3h&5E!#93Bg00dUS5FQ4B!#8z'S5G!#5mB!t#EQ5F!#4X%5DQ!tk%H!t0+!#4JH!w/&!w|'f0!u`&If1!wn$f1f0O2!~w,vf1!sH&J!x=%KQ3:f2!x:$J!s@&L!~|0!~j+f0Q5@!y,&!z~$!~C$1wf5O6O2!xo%?2Hx!tg$?!s+$0Q1=Q5>!#z/'!|/$!#z2;0;6S5M!uH$wQ1sg01MiS5NQ23p,1Mg00AIS5OQ5?O1g00;RS5Pg00<2S5Q!zG&O1S5RO!#7A$>p,3GwkQ3Cf4O6Q!sn+Q5OQ3DO1S5SQ5PQ5QQ3D!uo$O1S5TO4Q!tQ%5S!s+$!s\'f0Q5T!t$'f0Q1Xg00B[S5UQ3DQ!#sg%lO2S5VO2S5W!#jUS!#va8S5XO1S5YO1S5Z!s;,[O2S5\g00eYS5]!uE&^!u\1\Q!uD/!u_$!$-n$2O1!uQ0Q5\f0!uQ'!~j0!st1R!uu/wf6O6Q1EQ3BO1S5_g01NjO6i2@3Gwk!y2$@!s+%!sl2_O4g01PI!s7,f0g00E4S5`Q3DQ1FO2S5a!yI'sQ1F!#:S$5bO1S5c!s<&3DQ1XQ1dQ1FQ!wJ%!s_%dO2Q2z!s6,eO2!$&g&S5fg00FhS5g!sF,hQ3:Q2O!s4&i!#N4&OQ5e!#5>%e!sB$!{w'S5jg00HFS5k!sk,lQ3:!tv&2S5mQ2a!s7&!sk$2bQ5e!sB$!sk,ng00HmS5o!sk,pQ5b!uS&5d!ui$!sS'qg00ISS5r!sS,s!sS-eQ3D!sS,tQ5d!s=&1sQ5`!#=J%2{O2S5u!vu,2{!vu&vO1S5w!s<%!#wm&!vx$2{Q5U!se0xO2Q2|!vp/yQ5g!sI0z!vn&!s4%{!vn,2|!vn%2|!sB$!v%,|Q5k!si0}!sM${!vl&~!vl&2{!si%2b!si$!vl/60Q5o!si/61Q5v!v='x!vj/62Q5r!sQ03!sQ,2|!#;p%!sT+4Q5x!s@%!vk%!#R=/7O2S65!vp,37!vp%66O1S67!z}'!#}B,!vu$37Q5U!so58O2Q38!vz-69Q5g!sN5:!w#&!s4%;!w#,3!sh$:Q38!sB$!v<,<Q5k!sn5=!sR$!u%$2S6>!w+&37!sn%2bQ!$#3$!sn-?Q5o!sn5@Q6!#@2$sQ68!w10AQ5r!sV5B!sV,!#Dv/!s^,CQ68!sE'!{$%!$$7&6DQ!zh,1S!zf1!sK+EO2Q3<!vh/F!zd$!sG+GQ!zW/3<!vV&<!zW16H!zW$!s\+IQ!zJ/!s\$2b!s\$!vD0J!zJ$!s\+K!yu,6E!v=0L!zH$!sO+M!sO,3<p,1S!sP,NQ6E!s>%Q1sf5Q4Pg00LkS6Og00MQS6P!}$'O2Q5{eS6QO1S6R!uZ+f0O2S6SQ3:f0!sN&S6Tf=Q4PQ6OQ!sf%!yK%Q6;eS6UO1S6V!sf,8O2S6WQ3:f!ys'S6XfEQ!t7%Y!sO,@O2S6ZQ3:f@!t7+[fM!t70!#6M$Q5ieS6\O1S6]!sf,HO2S6^Q3:fH!sN&S6_p-0!s%+Q!#N--1!#Zd+g00ZhS6`!#Y;2!#Yy%FO2S6aO3S6b!#Z:0EO2S6c!s\'`!s_-vO3S6!#Y?%!#[j,1QcS6e!s1%RLS6f!tQ$!t-$gQ3wO3S6h!t11GO2S6i!t1,!s/&]!#[W+!sv$Q6g!tC&jO3S6kO3S6l!tM'z!vQ$!#[$'!#Zs74ef2!#Zx/5O2S6mf6!#H:,6nO4f!s]+!#j<%3!s\06O2S6o!s\/O4!#[:C!#[Q<a`S6p!#I5U!#fq$!|%$q!#YP/O6S6r!#g}I!#Z2$!#kA%cNS6!w8$6q!#\7&_O2S6tO3S6u!s9'7O2S6v!#[\+8S6w!#YQC!#Kf9!#j<88O6S6x!#^HGQO2S6yQ5F!#Y4&!y~$z!#L%&6{!#[=E!s=9!wZW6z!wO4|!wOJ!#NK$=!#LS$6}!w]+Q!wX&zQ4BO3S6~Q6y!wB-!w?[!#P>VF!#O}070!x-;9O6S71O7!#]/a?O3S72!#pf073!ybR:O6S74!tXX6v!#c7075!t3;;O6S76O7!s$%!#r0N3GO2S77!u[$!#a>05[O2S78O3S79!tP+:!#_|N!#_t$!#_l$i2A4__x5!s4$Ai2B4__x!sT%B!s+$9i2C4__p!#m?$Ci2D4__p!#Yz$Di2E4__p!#LL$E!#9dA5vg00e<S7;!#=5%7<!#=M$f3!#?v'f6O2S7=f4!#?k+Q2af7Q3:f5!#;F'bQ!sj,>!#D\&vf5!#T4$7?!#LO'f3O2f7!sr0!#;x&if4O2S7@f:!#aQ02rO2f5O2S7AQ2af;Q2aQ4~f<O2!s$%Q!$?s$!sR$5[O!#aDU!s+$A!s+$B!#sn$!s+$C!s+$D!s+$Ef!ty$!$ES,f!$DX%7B!s?$!$D~+f5!s?&CQ3^!ts,yQ2n!#>X%JO2fDfJfC!#I4&!#bU'KfIf1fPp+01ZO>!#W=$i2F2H0!s2$Fi2G2H!yW%Gi2H3H1!s?%Hi2I3H1!s@%Ii2J2r2!s2$Ji2K2q!s2%Ki2L3H1!#cY$Li2M3H17!s3$Mi2N3H16!s3$N!sk'O3H1!zq%Oi2P2r1!s2$Pi2Q2q!s2%Qi2R3H1!#Y6$Ri2S3H1!t:%Si2T3H1!sM%T!tr'U2H9!s2$Ui2V2r!u2%Vi2W2q!s2%Wi2X2H!tp%Xi2Y2H!to%Yi2Z2H!tn%Z!s+$Gi2[2H!tm%[!s+$1i2\1q!s1$\i2]2H!te%]i2^2H!td%^i2_2H!tc%_!s+$Fi2`1H!s1$`!y_+Q5d!~3&DO2eO5!#by+5\Q!#bj+!sP$\Q5_!xQ&!$^T/!#[_8!sp,1XQ5U!#gb12KO2S7EQ5VO2S7F!tR&G!tA27GQ1SO2S7HO2O2S7Ip+01A!#d8$If1f2f1Q5aQ5fQ5hQ5jQ5lQ5nQ5pQ5qQ5sQ!#S\3Q7E!#<{$7JQ!#W:'7E!#W:/!sI+K!#W:$!s6+L!#Kb,7MQ5g!sA,NQ!#W&-7L!u:%7L!#W&07OQ5k!s[,PQ!#Vr-!s[$2bQ7L!#K`07QQ5o!s[,R!#V@+7K!#K_-7SQ5r!sN,T!sN-LQ7E!sN,UQ7K!s=&1sQ65Q69Q6:Q6<Q6=Q6?Q6@Q6AQ6BQ!#O82uQ5yQ5zQ5|Q5}Q60Q61Q62Q63Q!#Sw16RQ6TQ6VQ!#K3$\O1S7VQ2aQ!#K%&!tq%WO2S7XQ6]Q6_Q!#7X4!s%3qQ3qQ!#JH;!$c&1HO1S7YO1S7ZO1S7[O1S7!tV$]O2S7^O3S7_!#Ie/7!z>$`!s:1ZO2S7aQ4b!#Jm1Q!#JJ2@Q7]O1S7bO2S7!#K]&7a!tz:HO2S7dO3S7e!sv'!#Jh&6iO3S7f!s='!#LP,6j!#~[+!#J{/!v6:7cO3S7g!tZ'd!sy'iQ!#M43!uE7bO1S7hO2S7!#Lq&7^!t14`O3S7j!u:4aO3S7kQ!#Lu&!#Ly7!$$pE8O2S7l!$$p/7m!#MB1:O2S7n!#MB/7o!#MB-!sR-9O2S7pf5!sR/q!#M\1;O2S7rf7!sJ/s!#M_\Q!#LaJ!#C\%!#H&$uQ4=!#GtN!#JIl!#D,%7O2S7t!#JT27u!#DrI!#Ls$4O2S7v!#JQ27tQ6yO3S7w!sN'YO2S7x!#J\e!tb@KQ!$<>+JO2S7y!t>&!s^A7yQ5FQ!#Ny'O7S7z!wV[!#N3O7v!#SR&KO2S7{O3S7|!#N>6!uI$2!w3$}O3S7~Q7y!vk~!vk-k!v`H4k!v`380!v`~!v`,6v!#Qm$81!vU-~Q4k!v<~!v<$!t8$7}Q78O3S82!#QV/!saB!#yQ,82!#V;&SO2S83!$4_j7x!#PN084!u{x!wI'4lO3S85Q4AQ7v!}%Iv!$2w+6vQ4MO3S86!yU-!uvE!$7&,!u2V79!#VQ088!w|M79!#S/&_O2!wy-!#S$&!s$/!#S4R!#S+$!#R|$i2a4__x!sL%ai2b4__x!sT%bi2c4__x9!s4$ci2d5__x10!s5$di2e!s5$!$Ee$eQ!#BVC!#S-'4!#S-+;O2f3O2S89!#R:'66!#Ru+8:!sY&6!#pJ'!sY$!#Rj2bQ2Of:!$$~$:!#DC$8;O2Q!#S]-8!#5W$8<!#S]+:O2S8=f<!st7;O2S8>Q3:f;!sw&?!sw29!#TV$8@!sw,6O2S8Af=!sw41Xf<!#K`$8Bf7O2S8CQ3:f7Q1XQ8B!}P$O2O2Q!#Rv$!$'-$;Q32O2f!#m~$f<!s9%28!#MN&!v6$;!#S<$8D!t6,:!t6&Ef;!v/%;!t3$E!#N1'!#U?=!s+G!#UcHa!s+$b!s+$c!s+$d!s+$ef0f6f=fCfJfDf<!#O/,!s-%f5!$31%RO2fKf;fBf2!#U5$fQp+01Ep+01Ip+01MOE!{L$:!#QI$!#R>$!s+$!#QP$I!s+$J!s+$K!s+$L!s+$M!s+$N!sJ-O!s+$P!s+$Q!s+$!|Z%S!s+$T!sz-U!s+$V!s+$W!s+$X!s+$Y!s+$!#Sj%!s+$!#Sd%!s+$\!s+$]!s+$^!s+$!#SM%!s+$`!w\'!$/[07I!$/[/U!%&g<S5!$LY$,2rc!vn-f6!$Ly$!sd$p+01Tp+01Df5!ve$f4!#TN,1!#S3/!#Sd/!$-D-!%$6+S8F!u+%f5f1!~C-!$Jq0!$KX+]!$KJ+!#I/-S8G!#I28!#nV%2!#nf34gO4!#Hc$!#G|'8H!$8L}!#AJ$5O2S8IQ4s!$D9%!#7w+J!#7wG!sr$8I!#7w%!vZ$!#<rM!$:Z_lO3S8KQ4AQ8I!u++L!sdA8I!u\$N!tq55GO8S8M!#9hN!y4,!#5/'2!$C6$8N!$9Y'!s<%!yk'!sP,1!#5Y$3O2S8OQ2bf3!s<%28O2S8P!sS12!#76%Q!sV%RQ3:f3f!#5I,S8S!#4t:f0!{[/!$:D+fiO5S8!~a%:!}[5!tJ%7E!|N$S8U!|QD3@O1S8!%Bp%S8W!|T7!{{-!{B~Q8IQ7{O3S8X!{:2Y!{:WWO2S8Z!{=7!yEf!#=O$[f1O2S8\!yH/!v_&Q!xH=Q!x+9f!#b40!wu126O1S8]O2S8^!#a~1!sO13!x4$_O2S8`!x7~!x7<;!wK1!u$$a!#4S3b!#JJM!sr+!uK$c!x?vXf2!tx&d!~^-!s<$_!x<[g01TJS8e!$a3%1xQ1wQ5!%/r71Q!%7g2S8fp,3FpU!$L50bQ5?Q51!t7&>!#rk,!$KZ1!$KEx!#7[$!#OU,IO7S8g!#QnH!$Ki%!$XS&!wvN!$g}-!}7'0!$Vo$8hf1O2f!s1$i!v>$JQ8NO2!wr:9f0Q35!#Cg4gO4S8j!x4%Q1wf7O6!w?31XQ51Q8fO2Q5A!wG~4I!|$BB!#PO+!$[Q%S8k!#PO,l!#VEI!#{A$!#=''sO3S8m!|x'fO2!}i&!sM/iQ5CO3!#Vw%n!x7bf2Q2bf0Q8PO2S8oO2S8p!#5P&vf!$Y6%8q!w9%1XQ8Q!#<:%r!xMA4!#w2%!#EL,!xM$s!xM0O8g01U\!}S07EQ1Sp,4FpUs!xm32OQ5?O2S8t!xh%S8u!uC,3{!xf+42!xfD!$u3BQ!$sgK!}E$5D!#6S'v!#T#O9S8w!u:,4TQ!$q?'8QO2S8x!#M{?9S8y!$q;8sfwO5!|Z=!#Qb$2zQ5?Q1FO2!#rE%!vs%z!#uGS5VO2S8{!$F0+5V!#Q6%|O1S8}!#u]25VQ7F!#uR'!sd%~!#uR,90!#uR%!sA$91!$Ep%!s4%!#C`&2OQ8~!#<q$8~!sB$!#CV'93!#u]%!sX%4Q3:!ta&2S95Q!#uh$5V!sf%2bQ8~!#uh096!#uh%!sf%7Q8!uO'7F!#uh-98!#uh%!sN%9!sN,8~!#uh-9:Q7F!s=&!vS%3D!sZ&;Q!v=+!$Q0'5VQ5WO!$P}&!sN%!$EM-9=Q!$Px$!sA%>Q!v2/9!$EL%9<!v22?Q!$Ph$!s[%@Q!v#/9!$EK%9!$EK19AQ!$PX$!s[%B!uW,5W!v#0CQ!$PS$!sN%D!sN,9<!$PS-9EQ5W!s=&!$Lf%!#<x6!s/3!s2+JO1S9!%Gb%S9G!s,%H!#=M0!s;%I!tY&J!v~,9I!v~-UQ!sI+!#|t%!s6+!#|t-9MQ5g!sA,N!w11!#|t%9L!w12OQ5k!s[,P!w11!#|t%9!#|t19QQ5o!s[,R!va-!#|t/9SQ5r!sN,T!sN-LQ9I!sN,UQ9K!s=&!$L\+!s[%V!v3+!$L\,!v4$!sK-!z@%!s7-X!v6/Y!$Lh&!sB%Z!v71X!v7&X!v72[!$Lh&!s\%\!v81X!v8&X!v82]!$Lh&!s\%^!ui-!zD1_!$Lh&!sO%`!sO-X!$Lh/9aQ9!zF%X!zF'x!s[&b!yG,1x!yG0!sI+c!yG%!s6+d!v7/eQ5g!sA,f!v61d!v6&d!v62gQ5k!s[,h!v51d!v5&d!v52iQ5o!s[,j!uc-c!v40kQ5r!sN,l!sN-dQ1x!sN,mQ9c!s='!v2%w!#ch$9n!$-I+1wQ!$-I-!sI+o!v2&!s6'p!v2/q!v2$!sA'r!$-I/9p!v2&p!$-I09s!v2$!s['t!$-I/!s[$2bQ9p!v22u!v2$!s['v!$,y+9o!v20w!v2$!sN'x!sN-pQ1w!sN,yQ9o!s='!$-IN6DQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ!$S|0!$-sRf=!$Rz$9zQ2aQ!$SA&!$Rp%9{fEQ6UO1S9|Q!$/4,!$S`%9}!$/1$fU!$S=/!zI%Q92eS9~O1!wa+fPO2S:0Q3:fP!sK&f]Q9~O1S:!sL-XO2S:2Q3:f!~L'S:3fe!sO&4!sO,`O2S:5Q3:f`!sO+6fm!sO&7!sO,hO2S:8Q3:fh!sO+9fu!sO&:!sO,!yQ%fp!sL+;f}!$2+$:<!sL,x!sL%x!yv&S:=Q!#Q2'!s%&!$-`96cO3S:>!#c4,!#EA$u!$-`%S:?O3!s^,6!$0]'^!sP,3vO3S:@!$/5'x!%0@$:AO!$-+/S:B!#cy?5!$-C56m!$,A/:C!s5/!%07-!$TI5!sv14e!sp1Df3!$TTf!$,sK!#y%%!$#_-!$SQ&8VO2O3Q7}!$#Y~!$#Y+!$w/&S:!$vcBB!$#\2:F!tfD!vD:!$'>Px!#Oc$:G!$'3;1OO2S:HO3Q4B!vUO!wi@}!#}l0:I!u'JB!s^2JO8S:K!#z?^Q!}u2!#y7'2Q!#y7'5!#gE$!#7p&!~l,!#\I+!~l&L!#wc/4!%=1%XQ8A!sg07C!t3&4!#LI$:M!s?%!s+8!#ub=S:Nf0f<f{f;!#Nj%zf!$D^%Ap+02<O!$Hc$!#tm;i2f3H2!$Hp$fi2g3H!vT&gi2h3H3!s@%hi2i3H3!s@%ii2j3H4!s@%ji2k3H4!s@%ki2l2r!$IY$li2m2q!s2%mi2n3H4!s3%ni2o3H4!$Is$oi2p3H4!$It$p!sk'q3H4!x0%qi2r2r!sR%ri2s2q!s2%si2t3H4!$I}$ti2u3H4!$I~$ui2v3H4!#uj$v!tr'w3H3!v$%wi2x2r!t?%xi2y2q!s2%yi2z3H3!tr%zi2{3H3!t:%{i2|3H3!sM%|!s+$ii2}3H3!tr%}i2~2r!ux%~i302q!s2$30i313H3!tr$31i323H3!tr$32i333H3!tr$!sF%2hi343H2!tr$34i352r!t+$35i362q!s2%6i373H2!tr$37i383H2!tr$38i393H2!tr$!u_&gi3:3H!{p%3:i3;2r!tY%;i3<2q!s2%<i3=3H2!s3%=i3>3H2!tr%>i3?3H!#yR$3?!sx$fi3@3H1!tr%!${}$!#{?~!#{?i!#WX>f0!#WW3:O!%G{%2OO2S:P!#as95?Q7E!#akf!#eCQ!#`E&7{O3S:Q!#`@_!#e6+[!#_g<Q!#dtD7E!#I9%1SO2S:R!#e#k!#d$Y!v:%S!#:f+83!#B>$TQ4AQ!#cma!#cY02KO2S:UQ:RO2S:VQ!#cQ>Q!#c71!#H{N!#JIu!$Ql,Q6YQ6[!%:e4!#C:$!wl,!#A$D8!%Kp+!vy9!#Nf%!y@%Wf!#9;$!#:<:!#3:~!#3:@:WeO<OA!%TpOW!%Tp-V!%Tp%!%e2%1Q1I!%~u6!#]41!s8$!%{k@S:X!%s|&:YO4Q!$by%=Q1C!%uM%!&8R$3O1!&7n,!s7%!&A1/VnS:ZO1!%X@$!si-!&8:$IQ7EO1S:[!sF5!&9;$!~W&37O2S:\O1S:]!sQ4!t\,_O1S:^!t_,:^!&D@,!&:$%!sb;ZO1S:_!sb-_!sb-37O1S:`!se=9FO1S:!&Ec,:a!tIL2uO1S:b!sb-b!sb'!ud@!x8%YO1S:cO1S:dO1S:!&<E,:e!tQ-7GO1S:f!su>1Q:c!xi%g!sj-g!tY+!wj&2QQ1BQ2RQ!&<w%XCS:hO2Q2UO3S:i!t&,3f1O2S:j!%H<%Y!s5%k!#Es&pB1121!t\$pQ1qQ1tQ!&DQ&Q51Q1FO4S:l!s@38^!s@&m!s@37EQ1hO4S:n!s@4GQ1SO4S:oQ1zO3S:pO3S:qO3S:rO3S:s!|X$f0!v:&=!$9b/W!&=a,S:t!&=d+2!&E#-:u!uK-!#I/$;Q23f0Q8^Q2HQ7EO5!&#Y$YXS:v!sA%:\Q37O4Q!s6'!#;&%!}u+g!wT%wO1S:xO2S:y!sV$!#Ix$zO2!s$;i3A2m'pB013AO2i3B1R!s3$BO2!#3pOX!#3p-W!#3p$!~kFO3S:{!z3%!~X%S:|!sY9e!sT&}!yu&S:~!sO82M!sO%;0!{y&S;1!sO8!~Z$O3S;2!}-/S;!{[9!~L$O3S;4O2Q:`O3S;5!sO9a!sO&6!s}17!sT9b!sT&8!t|+9!sO9!uv&;:O2Q:fO3S;;!sO9g!sO&<!vG';!$1e$QQ!}#+!|v+Zf1!#Oh+!|s0!{O%W!{O:X!{O/;>Q!{92!z/?!z%'!y|%!yzPY!yz/X!%h^D!s|IZ!s|/Y!zx1!zK%!z$%!y]%!y5%!xj%!xB%!ww%!wT%!w1>\f1O2S;?!w4>Y!w4:Z!&J@-!w1V!u|G[!u|/Z!#>h02Q!#=w'!~/22Q!}t1!sC3}!#8Z,!s>-!}R+!s>32!#;I;2Q!}0+!s>36!s[?8!t8:!|U'!s>3<!#:\0!#:B-4!x0%@!x?&]!s5%A!x?>Z!x?:[!|M0B!xBU!|EP]!xI/\!#C-$;C!|HA!sv4;C!x}+4!x}<4!x}?4!x}:4!x}:4!x}?4!x}:4!x}?4!x}:4!x}:4!x}@6!xn%D!x}&_!#6IA\!xz:]!~;Z!x_>^!x_/]!~&15Q:Xf1!x'75!x'?5!x':5!x':5!x'?5!x':5!x'?5!x':5!x':5!x'@7!x'%E!x'&`!s5%F!x->]f1!x-8^!&Z]73!#Cw-;G!#Cw81!#Cw0!#Cb%1!#Cr11Q!#CR,!x|<!~oOa!y6/`!&3IE!sm9`!sm/_!y}17Q:Xf3!y}78!y}?8!y}:8!y}:8!y}?8!y}:8!y}?8!y}:8!y}:8!y}@:!yn%H!y}&c!s5%I!y}>`f4!y}8a!y}86!y}0J!y}94!y}84!y}24!y}H!uq/9!x8?9!x8:9!x8:9!x8?9!x8:9!x8?9!x8:9!x8:9!x8@;!x%%!%s4&d!#8<Aaf5!x58b!x587!x50L!x595!x585!x525!x5E!#32Oe!~C/d!#HBE!vO+!y4?<!y4:<!y4:<!y4?<!y4:<!y4?<!y4:<!y4:<!y4@>!y4%M!y4&g!y4Bdf8!y48e!y48:!y40N!y498!y488!y428!y4F!ul/=!wn:=!wn:=!wn?=!wn:=!wn?=!wn:=!wn:=!wn@?!wn%O!wn&h!wnBef9!wn8f!wn8;!wn0P!wn99!wn89!wn29!wnC!}zPi!}z/h!}zN?!xm:@!xm:@!xm?@!xm:@!xm?@!xm:@!xm:@!xm@B!xm%Q!xm&k!xmBhf<!xm8i!xm8>!xm0R!xm9<!xm8<!xm2<!xmD!uj/A!wT:A!wT?A!wT:A!wT?A!wT:A!wT:A!wT=2V!wK&l!wKBif=!wK8j!wK/21!w59=!w58=!w52=!w5A!|zPm!|z/l!|zNC!x4:D!x4?D!x4:D!x4?D!x4:D!x4:D!|b@Ff1O2!x:&o!x:Blf@!x:8m!|_8B!|_0S!xP9@!xP8@!xP2@!xPB!ue/E!w7?E!w7:E!w7?E!w7:E!w7:E!w7@G!w7,20!w7BmfA!w78n!#\o/T!w:,C!w:0U!w:9A!w:8A!w:2A!w:?!|bO21!|b-20!|bNG!x9?H!x9:H!x9?H!x9:H!x9:H!x9@J!x9-3!x9A20fD!x9721!|J8F!x60V!x69D!x68D!x62D!x6@!uc/I!vp:I!vp?I!vp:I!vp:I!vp@K!vp-4!vpB1fE!vp82!vp8G!vp0W!vp9E!vp8E!vp2E!vp=!{~P5!{~/4!{~NK!wo:L!wo?L!wo:L!wo:L!wo@N!wo-7!woB4fH!wo85!wo8J!wo0X!wo9H!wo8H!wo2H!wo>!ua/M!vV?M!vV:M!vV:M!vV@O!vV-8!vVB5fI!vV86!vV8K!vV0Y!vV9I!vV8I!vV2I!vV;!{EP9!{E/8!{ENO!wU?P!wU:P!wU:P!wU@R!wU-;!wUB8fL!wU89!wU8N!wU0Z!wU9L!wU8L!wU2L!wU<!u_/Q!v7:Q!v7:Q!v7@S!v7-<!v7B9fM!v78:!v78O!v70[!v79M!v78M!v72M!v79!zdP=!zd/<!zdNS!w6:T!w6:T!w6@V!w6-?!w6B<fP!w68=!w68!&O\:!w3,P!w38P!w32P!w3:!uZ/U!ur:U!ur@W!ur-@!urB=fQ!ur8>!ur8S!urDQ!ur8Q!ur2Q!ur7!y}PA!y}/@!y}NW!vq:X!vq@Z!vq-C!vqB@fT!vq8A!vq8V!vqDT!vq8T!vq2T!vq8!uX/Y!uX@[!uX-D!uXBAfU!uX8B!uX8W!uXDU!uX8U!uX2U!uX5!yIPE!yI/D!yIN[!vW@^!vW-G!vWBDfX!vW8E!vW8Z!vWDX!vW8X!vW2X!vW6!u>5_!u>-H!u>BEfY!u>8!'Yr8[!u>DY!u>8Y!u>2Y!u>3!xmPI!xm/H!xmE!v=2a!v=-J!v=BHf\!v=8I!v=8^!v=D\!v=8\!v=2\!v=4!tb/If]!tb8J!tb8_!tbD]!tb8]!tb2]!tb1!wwPM!ww/L!}fF!ua'Kf_!ua8M!ua8b!uaD`!ua-S;\!ud,`!ud2`!ud2!tQ5N!tQ8c!tQDa!w48a!tN2a!tN/!w2PQ!w2/P!w2F!uM1P!uM8e!uMDd!uM8d!uM2d!uM0!sc+e!sc8e!sc2e!sc,!v0PU!v0/T!#35E!tb$g!tb8h!tb2h!tb-!sK+i!sK2i!sK'!u,P!$IJ-2!$IJE!t:%k!tJ2l!tJ+1sg005<S;]Q1{f0O2S;^g01Ze!'iG<!'Un'p,2pbf!tX$BQ!&ou,Q;]!$Vs3?f0O4Q1zO3f!to'>f0Q3Cf~O6!sW6!&oP$!sX&1O2!$bE%?O!%s&$!%^Y'sQ;^!$US$\9S;_p,1Sf1O2S;!'Ms$NQ3:f!u+$O!&Dx$!#JJ$2S;aQ2aQ;]g01]K!uH-3uspp,1S!'~Q$4S;b!su%c!sr'Q7DO2S;d!$gi%!&hF'1FO2S;e!%oz$;f!s\%gO2S;hO2S;iO2S;jO2S;k!|3$?!|9&!vL%2Z!wA%lg01^]!wAQCg01`1!$y#$k!$h_~!$h_V!&Ki-!&Kl6!%060!%0$'6d!&]7$;m!&7Z/!&6m$f!t>$7O2S;n!sM&o!%0?2!&9=-!%0{+uO3S;pO3O3S;q!&7J7S;r!%m?A:C!%/c,4e!%/>-S;sO4S;t!%/BY!&3sKB!%'n+7wQ7!&[I/;u!%/2Z!s=9!&V[<7O6S;v!&V[<!&Ux<6x!sZ<1!tmR!%/EE4=!%n[$;w!%1F/Q74!&XgY7!&W51;xQ!&Vr+O7O7S;y!x8Js!ta0!&&@a!#5p$C!s+$D!s+$Ei3C4__p5pB013C!}CB!&%:'!&r^+f5O2!&Ur-S;zQ2aQ2aQ4U!'7J02!'7a$;{f3O2S;|!&VD$2af8!sW&2bQ4x!#5l$}f!'GI%:Mf:O!#R,,S;~!sN$r!#8r$!#?8%!#?>&!%~L@!&U'5pB113C!&U1%;!t?%!&Tc%S<!%aj$!uf$BQ2OO3S<1!&Tu$f<!%0X&!'w[-!%\g+Ap+02\O<!w_$!$uN~!$uNX!v_$!&t]-2ef0O4!#<#5lQ2aQ!#;o/!'u65:d!$tc%<!vU$3O2!'yi'!#<9%<4!sn$!#<?$c!st&;dQ3N!y5+Q5U!$n6%2S<5!#;j$<6f!%69+X!&y`1!sP%7!sP&8O2S<9O2Q;g!#Fx$!t|&2?O2S<:Q!%pi3:xO2S<;!to'<O2S<=O2S<>O2S<!s\$@O2S<A!#<z5:sf0O2S<Bg01aO!#<zPDf0!w-5<B!w-,!vJG7K!um&C!v?$!uo/!u@%DO2S<EO2S<!vD$GO2S<H!u@/g01bcS<IQ!+7C$p+02^p+02E!#J%%sQ;^g01dAS<JQ;`Q;jf4!'6=$S<KO3!u7/O6Q!sb%^O1Q<IQ2Zp+02_p+02]f0p+02K!yb&!sq%<@Q!si<]!si%!#O'$^frf0fB!v?&!sc&G!sc9frO1!#E7/:vQ2!'0w%?!'20+S<Lp,3GzkQ3Cp+01CO6!sP-!#E$%S<Mg01d\S<N!s@0!%|:=!$}v-2p!$}d3<OO2S<PQ2KQ8wQ!%do9p+02@!y9$!%du&!%38~!%389!%lv$!t~%Q!%CN-!%3@^1vf2!sz&RO!%l3?!%qZ4p+024O!tB%:!%-;c5FQ7{!%-;B!'1k%KO2S<S!%-;&S<T!%4S~!%4S9<QO3S<U!%4[$<V!%4Hs<OO!&$a%<WQ!%ppT!wc2!v75!&V>$1O2S<X!#FrC!#FPB!'Qo,S<Y!{EJH!s^$!'V4$oQ10Q30O1O3S<Z!veJS<[Q1s!%tb$2xO2S<\!{=$L!'@w&E!sy%2S<]!v^1S<^!'P5&p+02<O!%ER$:f0O<i3D3GzkpB213D!#41,<PQ2KO4!%<-%!#;;$<!%XY$Q5[O2!tY$!#l@$s!%$B$!sG%!#;T$_!#8e%`!'Sl&!'@z%!s|%2O1S<aQ1SO3S<b!#Si&g01f3S<!%_S&<`Q!se$<b!%@p%<`O2!t]&5UQ2K!t9&d!tn$!tU'S!#79%>!s[&1SO2Q<ag00CXS<e!tO%!#Q0~!#Q0u!#ON,!#NoD!#MkD!#IhKKQ4AQ<U!{P+f!#Iktp!#IcF;zQ!#H;$2OQ!#7^/!#H<d!#H%$!#GtO`!#Gt~!#Gtb2OQ<PO2eQ5`!}C,g!%i8+<P!%i8+<_O2Q2z!sN,h!#MS,<iQ5g!sA,j!%i,/<hO2Q3:Q<hQ!%i,/<kQ5k!s[,l!%i,/!s[$2bQ<hQ!%i,/<mQ5o!s[,n!%h]+<_Q!%i,,<oQ5r!sN,!'Hg,<hQ<P!sN,qQ<_!s=&!%h1P!%F4~!%F4'6]Q!'<&0!s%8!{i3!s%0!&py?7YO2S<rO3S<s!#\O&i!#\a+:>O3O3S<t!%f:-!&oq46iO3S<u!#]A,vO3S<vO3O3Q!%f=$S<w!tY&!s/>!&o_5aO3S<x!s='bQ4]O3S<y!#^{:2{O2S<z!#^{$<{!u$'!%hE'cQ;pO3S<|!&q+4!tf9!&M@+!s$/S<}!#_38!%h;&9Q7lO4f9!#_4&0Q1sf7O2S<~!#_>/=0!&oF36of2Q7p!sd$4eO4O4S=1!%g{~!%c8+!%g{6:cO2S=2O3S=3!&eF0S=4!%fDY!#aFJ!&n07!%f6%ZO2S=5O3Q!&n,/S=6!tbC!%hJ~!%hJ-v!#G+$=7!%hJ56yO3S=8!';w$=9!#CY+!#chX76!#`};!#ch8<O6S=:!s[R=O6S=;!s[R>O6S=<!s[R?O6S==!s[;84!suR@O6S=>!#e?Xk!#d@0=?!tJRAO6S=@!s[RBO6S=A!s[RCO6S=B!s[RDO6S=C!s[REO6S=D!s[<!'~sV;!#44&!&zR$>O2S=EO3S=!'CX$!s<%OO2S=G!#Re'!sw@!sX%TO2S=HQ4AQ7}!|s'7!u/vy!t?'KO2S=IO3S=JQ4AQ!t|J!tq&y!tq-!tZV!vJ%!&{RI!tn%!v4-O7O7S=K!#l\-O7S=L!s5/!#4M':JO8S=M!&ocf!s+$a!s+$!'wu$c!#It@i3E4__p!t&$3Ei3F4__p!t2$3Fi3G4__p!t:$3Gi3H4__p!sp$3Hi3I5__p!&pI$3Ii3J!s5$1!s5$JS=N!#BD_!&pg69O2S=Of5!#GN,=P!#nJ+3!#nJ+9!#nJ1=Q!#Gd'f2O2S=RQ!'r?$!%w-$=S!%w-/5!#]:$=TQ1XQ8=f4O2S=U!ss'Q2af=Q2af>Q2af?Q2af@Q2afAQ2aQ4~Q2afB!#TI+!+as%=VQ2afCQ2afDQ2afEQ2afFQ2afG!#fX%!#p&$7!}a&W!+Y+,f7O2S=X!#on$!sP+9!|&&Y!sP/9!#ij&2bQ=W!#pJ$bQ=Yf7!#pJ-!s$,S=Z!s5/Q7C!vO'[!#OL1!#OXN!&p<:!#Op;!s+$!s2%F!s+$G!s+$H!s+$I!s+$JS=\!+J#%JQ3IQ3HQ3EQ3;Q3!'dg%fC!w0&]Q2yQ2sQ2of6f=f!$'8+f5p,1S!&qV/fJf;fB!'GO%2hO!%t1$!&q4~!&q4~!&q4'!#NW+!v1%^e!#NF~!#NFW<T!u#-!#Tn~!#TnL<SeQ5`!#]p&!#Tc+2K!#Tc,!'vI%!#^=&=_!#3l+Q5g!sc,!#T],=_!#T]$=_!#T]/Q5k!sU,!#TW,!sU$2bQ=_!#TW/Q5o!sU,!#T%'!'uj-Q5r!sH5=_Q2K!sH+!#`<$=_Q!#TH~!#TH~!#9,:!$2;4wO3S=`!&;#,i!'Aq$=a!#SG&=b!s^&!s/Y!#Tm+eQ!#SF0!#S,'<rQ!#Rw/S=c!#R_;=d!#R_=4g!'Bc-f6Q!'i%0!$3#&6Q6o!sE$41!#RE$e!#REB!#Q$D!#OD~!#QJ${Q4jQ!#Nrd!$2IV!'a\<!#Oh<!#OM<!#O2<!#No<!#Ln<!#Nn<!#N9<!#M/<!#Ll<=BQ!#E|2!#Ey=f!#Ewi!#h[<B013!s2%F!s+$G!s+$H!s+$I!s+$Ji3K5__p12!s5$K!#3;Y!&<i07=!&;y-S=gQ!&<L-!#8R,!#Bm$hf3O2S=i!#DD-9Q2af:Q!'b9%f<!#DX4Q7C!#D^/fB!#DE/!#Cd+4!#D6%j!#Cd-4O2S=k!#D616!#D6%l!sP/6O!#D6,j!$6=$bQ=lf!$nf3!s$5Q!&>\&S=m!#D,]!#Cs_!s+$K!#Cv77BQ36Q!#Cl0!#Cj3Jf;!#C[+!#=v$!#C[~!#C[~!#C[2!#>U$3eO6O6O4Q5OQ<PO1S=nQ5]!s1$O!,-U,=nQ<`O3S=oQ<bO2g01fNS=!$X'&afu!#w7%=p!$0|%c!s>$!s<,!$24+c!s;%!$4'$V!#xW%<`!|Z&;^!$6$&!#Mv$q!z\&2Q<aO2!$5s%=r!yZ-!'Ah$!+;a&1S!so4!#yg$!$$2$<`f2!sm,s!sm6!sa$f9!$3a%=tQ;kQ2aQ!$Ne%!s]$uQ!$9t'2!$Ne/!{]$S=v!sW$]Q;b!sV%w!sS'!$NF$=xQ2bQ;f!sC%y!|;%S=z!sL&3!t~1!&3z$={f3!sM%|f0!t['!}}$}!t[,5!t[05!sV%~!t[,5O2S>0!sS'!t[%>1!t[&!sC$!}p&S>3!s|,6!s|0!~o$S>4!s|,6O2S>5!sS'!s|&6!s|&!sC$!&Yo$>8!sJ&7!uW+={!#P^$S>9f!tf'8!t=08!sE%:!t=,9O2S>;!sS&9!t=&<!t=&!sC$=!sZ%>!sZ,:O2S>?!sZ&:!sZ&@!sZ&!sC$AO2S>B!sH&;!to/;!st%Cf0!ss&<O2S>D!sQ&=!ss&E!ss&=O2S>FO2S>GQ<gQ<iQ<jQ<kQ<lQ<mQ<nQ<oQ<pQ!#u22!&sqM!$/Y&!t3$H!#J{'!s='!#J~&;eO!&i0$!sT-I!#:5,>J!+>Z+!sD%K!#K2/>I!#K2$>I!#xi0>L!+>O+!s^%M!#K;/!s^$2bQ>I!#xl0>N!+>D+!s^%O!#Jz+;e!#xo->P!+>D+!sQ%Q!sQ,>!,YG&!sT+RQ;!v9$>IQ1!'jG~!#K%$7VQ!'j'&fU!&_M$>SQ2aQ!&aZ&!#[P%>T!#K&<!s%8!#ve:iO3S>U!#J@&!&_:'!#xr$\O2S>V!#y1,uO3S>W!#J$$!'g_?hO1S>XO2S>Y!t&'a!#KM+!s/&!'iW&!$W7-6jO3S>Z!#K5'>[O!'i]<!'iO7!#zY%>\!tq8!'i?'>V!s8'j!t^3!$Y%-!+7D+!ur$]O3S>^!tl,_O!'iMS7lf4!#xf%!~J$`O4S>af2Q7oO4S>b!#ME17pf5!sU&!~\$cO4S>df3Q!'h`~!'h`7=3!'h`P!#w8D!#Jp=!tc@t!&aM/S>e!+5`\|!u~U!&a?+kO3S>fQ6t!&df~!&df'6!#lO&S>gQ=>!uj~!uj%!'da-7!+7BQ!'j>~!#o,$!#|L64iO3S>h!'irQ!#r\VBQ5FQ82!wW+i!#s4F4k!'g4$>j!$]z/S>k!x:E!'ewD!'d@P!uk\!uA&i!uA&l!u;+m!uyG>lQ83!';x%!+d~+!#TZ$S>nO!'dMo!s+$!#sh4d!s+$ei3L5__x!#TK%Li3M!s5$3!s5$M!sJ$!#US&!#<YO!#rp6=!&jH1!'dJ6=!'dJ3f?Q3:f<!#>2%!#U;'!'bX$!#U:$;O2S>of>!s^0!#BB$!sw$B!'c~-!'ct-<O2S>pf?!s_7>O2S>qQ3:f>!#AX%r!'dm1<!$M_$!st+9O2S>sf@!st-!#H=%Q1Xf>!+9\%!#K;$f?!$I'$>t!#HM$!uK&>!#lr$>u!tV&1vf=!'V@$>!s`$f>!s9%!'ds1=!s]&v!t?&<Q1Xf=!t0&w!#LW'>wQ1S!'eg$!$C_3!s+_!#siZ!'e#%pB113L!s+$M!s8$!#W4%f0Q3:f!#jB%!w[%DO2S>xf7f>fDfKfRfEfLf=!'Hq46fSfgf<fCf3fJf2fQf1fXfYp+02hp+02lp+030O!#VA$!#Vk@fpB213;!s+$<!s+$=!s+$>p!&it,p!&im~!&imsi3N1P!~@$Ni3O3_H!#~E$O!#T>$n201100001012!s/$0!#Tf$`i3P3_H!$#%$P!sSEQ2_!#a?$Q!sR=i3R1apB213R!s]$!$dM&<ag01gnS>yQ=oQ<bf0O3S>zO6Q=nQ<J!s;/{O6O8p+02O!#X63lQ!#WlGlQ!#WL;lf8!#WL%>|Q<AQ2aQ!#WA/Q!$io0!#U0%}!sN$v!s+$w!sT&=xQ!$fK'<6f2!$iY$2Q<8O2S>~O2Q!#WM$!t$+2?!{]%<;!s}&?0O!#V:&?1Q=|f0Q!#W@/!tZ2!#WB$?2!tT$~Q2aQ>!$oX$NQ>1!tZ05!tZ%5!tZ%?3O2Q!#WL$!t$+!tZ-!s}&!#bz'S?5!tR,6!tR2!#Wp$?6!tL$4!s+$!sT'>6!tR06!tR%6!tR&7O2Q!#Wz$!t$+!tR-!s}&!#5[%S?9Q!#X'-!tR2!#X,$?:!tt,9!#XM/9!sF%;!tl$;!tl'<!tl09!tl%9!tl&<O2Q!#XQ$!sx'!tl/!sw&=!tl'>!tH,:!tH0:!sF%?!tH$?!tH'@!tH0:!tH%:!tH&@O2Q>A!tH-:!tH/!sw&!#v0$?BQ>C!v4+<!tH0<!sH%CQ!#Z]'=O2S?!#iM&>E!tR0!'av$f=!tR&EO2Q>F!tR-=!tR/!#[`$?!#TP$?G!t0,>O2S?H!v&,>!#Zu$?I!t:0>!t:%>!t:&J!s~%;f!se%K!tD->!tD/>!t=%LO2S?M!sG&?!#\Q-?!sG%N!#\Q'@O2S?O!t],A!t]&P!t]0A!t]%A!t]&Q!t]+AO2S?R!t]-A!t]/!wH&SO2S?T!t2,B!t2&U!t20B!t2%B!t2&V!t2+BO2S?W!sq%X!si+!t5-B!sB%Y!sB&C!ug/C!sB%Z!xp+D!tK&[!tK0D!tK%D!tK&\!tK+!sR$]!sk%!#fe&E!tK/E!sB%_!#_jy!$xf'?`!$'d+51!$'d,5O2Q2z!sN,a!#_a,?bQ5g!sA,c!#_^/?a!uk$Q?a!#_^0?dQ5k!s[,e!#_[/!s[$2bQ?a!#_[0?fQ5o!s[,g!$'v,5!#_X-?hQ5r!sN,i!sN,?aQ5!+r[+?jQ<5!s=&1!+vp2!sb%k!'Fd,!sB-!v7+7!v7%!s^4l!v?/m!+vZ1!sI%n!vG1l!vG&l!vG2o!+vO1!sc%p!vO1l!vO&l!vO2q!+vD1!sc%r!vW-7!vW0s!+vD1!sV%t!v_-l!sE-!s^,uQ<7!sE'sQ>HQ>JQ>KQ>LQ>MQ>NQ>OQ>PQ>QQ!#ce~!#ce@Q>SQ>Tf]!#ck$?vQ2aQ!'Ey&!w8%S?wfe!sE&x!sE$!'Eo%!sE'y!$0<B!s%>!#d>9>YO3S?z!#aH&^!#ac+!#b5$!#c}@>XO1S?{O2S?|!si'!#c}<6a!+NM1!+NKB?|O3S?}!#cP27cQ!#ejF?{O1S?~O2S@0Q!#e,??zQ!#dl9?|Q!#cy;O3S@1!#c~=!$]g->O2S@2f8!$2J,4Q7rO4S@3!++h'7p!+t60f!+OK<?O2S@4f?!sv-5Q>`O4!+NW'7nf7Q>c!'GP$S@5!#df~!#df1!$^V13@O2S@6O3S@7!#e#0S@!+NdZ!$^Vf9O2S@9O3S@:!$^Y1@;!#c[Y=@!#[ZA!+0q$cO2S@<!'Hy2@=!#ay~!wj2=8Q@<O3S@>!um-?!um[A!#cBA2!#i60@@O7S@A!ue~!w3$!$b<&4sO3S@!%Fp,>fQ=2O3S@C!#i<~!#i<%=5!um+DQ=BO7S@E!up~Q!#i?4=5!{C0F!ub}6t!ub+GQ>eO7S@H!ub~Q!#j61>hQ6tO3S@I!#j'b>i!#gX;!v;9>kQ=!$_RD!#46$y!#gq$@J!#j40@K!~e%L!u&+!#gF-S@M!#gM~!#gM+pB013L!s+$Mi3S5__x14!s5$Si3T!s5$!%J&$T!sV$!$>-6!#@4[!#gq6?O2S@N!$=Z/@O!#gw7!sP$P!#gz-S@Q!$=$$>rO2S@R!#gy1>pf@O2S@!'kJ+@T!$=I$3:f?!#BU&@U!#g1/:!,\8%!#g1&=O2S@VfAO2S@W!#h&-6ZfGO2S@X!se0;!+$;$@Y!sh,>O2S@ZfB!u-/[!#Hh'!t$%\!#Q-$!ta']!sz0>!#hl'>of!t+$^!#he1:Q1Xf@!#he&!#O{'1XfA!#ga$@_f:O2f!'rf%1XfB!s>$f:O2S@`!tC%!$^9&@!#hQ$@b!sl'vf?!#i0$@!se$f@!s9%!#i0&S@!#L1%f?!s`&d!#U-'>tO2S@e!tC%Q>t!#i+$>O!#i+US@f!sSJ!#i;q3S!s+$TpB!+~W;3:p+01@Q1XfN!w7&g!#T<$[!#LR$@h!x\&T!wH%2Of!s=$if9f@fFfTf[fbfGfUf\f?!#i{48fc!t/$f>fEf5fLf3fZf2faf1fhfjp+03@p+03Dp+03HOQS@!'NL%!#gQ,!#j,92g!s+$!,uH$~pB21!'Zk$!'Vu%!'U<$3!sJ,!'Wt$!'[&$!'X;$!'XN$!'Xa$!'VS&!s2$!tL$!#k5~!#k5~!#k5:U3_H!#vQ$U!s+$N!#j/&101!#j[9V3_H!#w;$V!#k0Bp!#l'Gp!#k|Gp!#kvApB!#kq5Q!#k_&!#kR$fE!#kO2<B!#kOG<B!#kO;<Bf7!#kO%@kQ<HQ!#kO'!#k3DCf2O2Q!#k%-!#jh,@l!#jh-!#jLDCf5O2Q!#jB-!#j%,@m!sk$!#ieCCf6O2Q!#i[-!#iB'@n!#iB$!#h~$!#hd>Cf9O2Q!#hZ-!#hA'@o!sc$!#h#=Cf:O2Q!#gu-!#g\%@p!#g\$!#gB$!#g88Cf=O2Q!#g--!#fm%@q!s[$!#fc&!#fY/Cf>O2Q?JO2Q!#fE%?LO2S@rQ?Nf0Q!#ea'!#eW/CfAO2Q?QO2Q!#eC%?SO2S@s!sS'!#dx-CfBO2Q?VO2Q!#dd%@tQ?YQ!#d2&!#d$/CfDO2Q?\O2Q!#cl%@uQ!#cSy7JQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ!,+q1?kQ?mQ?nQ?oQ?pQ?qQ?rQ?sQ?tQ!#]e~!#]epQ?vQ?wQ?xQ!#]3^!#Y=,!#WOD!#V2D!#TmD!#SqD!#RjD!#Qv~!#Wb$|Q4jQ!#QZ,S@v!s`+!#J+~!#J+:!s+$Sp!#Iry@OQ@QQ@RQ@TQ!#HA32KO2Q!#H,+S@wQ!#Ct~!#Ct^Q!#B:~!#B:~!#B:~!#B:fp!#B3Mp!#B+~!#B+{i3W2EA!sP$Wi3X2P!s\%X!&0@%s!%[C'!%hF$+02`Q51Q4r!+[E;11Q2~!%h4'@x!s1,y!}Z4qQ!+o,2yO!+o,2S@z!#ih2!&$d%!&$]'g!+1[0S@{!#hIC!#\^V!#`k'lO3S@|!#YA1}!%<@:5O6S@~O7SA!,/uD!tN@@Q!,&z-SA1!#_<ZG!ty;6O6SA2O7SA3!#9#H!'pJ%m!tb+4!#8lW!$CK9!#UB'2!+^`$A5f0!+nm%A6Q;|!sG&2i!s9%7f6O2SA8!#R'$Q1vf3!+Yp$A9!#U19!#7N6!$=u+2nQ35!#RL$!%[K7p+024p!%p0+!-5m&1!%hB4!%h8-!#du?m!vn0!veA!vA$!+ax%!u^%:QA:!ua$127f!+q%-O1SA;!tm'!%nnd!%AG$@yO2SA<!tzB!%ny%!sS%=!%ny'A>!vF_!#c]$8mQA<!+`j-8m!#k@$A?!v_PXQA:!to$!s1&4rO2!ve'Q!vV'!z[-!u'>!}?Q!}<93O6SA@!#4RX!$O`$B!+dz$AAQ!%n_/ABQ4IO7O7SAC!~>IA?Q4AQ!%nVK!~'92af1!~&'Xf0Q28O2!%nu$AD!$>{%AE!wO&8q!#cr$!%nv2!}Q239Q52!}A11D!%rS&p+02KO<!%o$%!#:Q&@yO4Q!$t^/!s;$f0!#VO'!&'w'!%o@'SAF!s?$sQ<BQ3NQ!$t:,!%o'$!s~%2O1SAG!$s[&!#W0;5UQ@y!#_b$AH!s~03:f1QA!$Jg%1XQAF!$tR+!#WX8!&Di'!'t~'!'tm'!'t\4<CQ1S!&E+%!s$%f0O2Q!#X9-@l!tV&3Q<6!tV+<6Q1EQ@xO1SAIO2SAJ!$t2$!#Wx$!#W6'@n!sc&7!sc+AJ!$r6$!#Vj$!#V0'@p!sP&;!sP/;!sP'CQ!#U:'@rQ!$;n'!sP,?!sP'OQ!#TT$!#T2$!$9W'!sP,C!sP&!#S~$?`Q?bQ?cQ?dQ?eQ?fQ?gQ?hQ?iQ!$5$2!#S~~!#S~~!#S~~!#S~~!#S~~!#S~~!#S~/!#S,,!sH;!#|pC!#{lD!#zx~:!wd$BQ4jQ!#zjM!#y0,!sH:!$dC~!$dC+!$c`K!#@H$AIO2!$ch9!s$9!#X<~!#X<~!#X<=@wQ@XQ@[Q!#x$34rO2Q!#wv,@aQ@bQ@cQ!#vC$!#v9-AI!#v9Z!s+J!#Y@~!#Y@~!#Y@~!#Y@~!#Y@~!#Y@~!#Y@~!#Y@7AGQ<e!#D-$!&2b~!&2b~!&2bs!#UT$!&25~!&25E!,5I/!#3KH!&25qa!&25~!&25e51O2e!#G9N!&/^~!&/^~!&/^;!&'h,!&&]D!%W>D!&#~~!&#~I!#C@$!%W`6!%r$~!%r$<!s+$!%SAA!x1`=PQ=QQ!%p<-4|Q!%p$,!%mL~!%mLX!%mI:!%m<]i!%m<~!%m<~!%m<9!$cD$3!%m9~!%m9XA>!t|-!#7r~!#7rLA=eQ5`!#\@&!$eJ+@y!$eB+AH!$eB$!#\e'K!%m90!sc+!$e+,AK!$e+$AK!$e+/Q5k!sU,!$dv,!sU$2bQAK!%m93!sU+!$d8&AH!%m91!sH5KQ@y!sH+!#^d$AKQ1!%m9~!%m9~!%m98!%j~,!%j5~!%j5kA<!#9S;!%eZ~!%eZK!s+$!%eQZ!%e41@yQ!%dx,!%bU~!%bU~!%bU/i!%bU~!%bU~!%bU9!#3q$!%bU$Q5OQ51O1Q5]!s-$O6!#w,$!$$P't!#lj'1!#su\<UQ4!/8n&:S!#sj%L!#sjK!#YR'0!&1D$AMQ1v!s6%2KO2SAN!#wf%!#5s$!#s|-!sb&<PQ1vQ7E!sN&PO3!&m/%<PQ!&m/&fw!#xV$!-x7&!#x6`!$_p${!#v_%jQ4s!#x6B!u\&XQ2K!#x<%QQ4rO3SAR!#xD&QAR!u-&AQ!u-,xQ<P!&o5+g01hISAS!uH$!%f|%!$+i4!$+C,!$'tD!$&WD!$&&D!$%H,<!#5KX!$$s9!$$X$!$$D0<O!#_9;!$$Ad7p+02!'NV$!$$A'<TQA>!$E4N!#<|~!#<|ZQ=NQ!&6X<!#H5]kOISA!#54$!#6B~!#6B~!#6B+=^eQ5`Q1X!&j`&SAU!#Dq1AU!#Dq+5UQ!sF&SAV!#D|$!s6+W!#D|0!sn+!#D|-W!#D|%W!#D|3!sU+!#D|-W!#D|%W!#D|3!sU+!#DZ'V!#D|1!sH5WQA!#Ox+AV!s:&!#Wy~!#Wy~!#Wy~!#Wy~!#WyY!$xD%7Q7{!#9y$!#X+~!#X+~!#X+g1XQ=T!$Js$!#X4~!#X4cQ!#6#~!#6#~!#6#3!#3J'2OO3e!wz-!$7eS!$6+J!{X%<V!$:4'!$67a!$5l'<W!$:=$!$5lUG!$5l&f3!usC!$@#BjQ<V!#GZQA:Q1XQAM!&~%$!#GC951QAU!#G8'51Q!#E0'yf0Q@y!/?}'3QAUf0O!,Ef$`O=Q4r!s5,QAP!s3,i3Y2P!#wi$Yi3Z2P!#w{$ZQ!0@a$sQ7Eg01i`SAXO4SAYeQAYQ1!0N0$;O1SAZQ5UQ:\QAZO2SA[O2SA\!tl$`!s<,]!'[Z&sQAZ!$sm$A^O1SA_!s<&:\!ut$\Q2z!s\,`!$vr,AaQ5g!sA,b!$Ab%!s4%c!#<t,`!#<t%`!sB$!%@;'AdQ5k!sf,e!sJ$!tY$2SAf!#=,%AZ!sf%2bQA`!%@{0AgQ5o!sf,hQA^!uG'[!%@s-AiQ5r!sN,j!sN-`Q:\!sN,kQA[!s=&!%DL%dQA!'sl$AZO2Q!v9+!s>%2O2SAl!#@;%!w:%Al!uY&Q2z!s3,!#@5/!s;%Q!v?/2z!sx&3O2SAm!tv&n!vT&n!vT0Q5kQ!sI&Q!vC/!sj+4O2SAo!sj&!,dP%Ap!#@_4!sI%!v&,5U!sg&5O2SAq!sD%!#@q1q!sZ2!tC+6O2SAr!sD&r!sZ,UQ!s<'!sT/7O2SAs!s>+!#AE~!#AEU!/8^1!x>&AceSAtO1SAuQ2aQ!/8T&!sD%SAvfUQAt!,df$!&&$&!sB%g01k4SAwfRfK!%#1$!vZ$!s5$3SAxQ1|QAxO1O2SAyeQAy!#=Q_!s%&!$WA0!&y}-!w;$7cO3!%Cb&`Q<s!%BO'SAz!sc&!s/~!s/'!&&D+_!&O^:7c!&O^1A{!sl'!s/5!tn|!%I3+VO3SA|Q=`!t|/!']`'!%ID'<!u?+u!&S2$A}!%HO/SA~!t23A|Q!'$Z1^Q<v!'$3+B0!sX3<s!/r<$!sX,`Q7a!sX-1!uG'!t;'!sj+!sAH!w0=!sJ+!s\+!sn,!sA=!$^h-:@!z/'B!%J;&!s/6!sr=!uIZ!ud~!ud3!uNT!&Wt8!s$~!s$H!$cC2!s+-6mf;!'+<$!%Mf&<~f;Q7n!%Ma56of;!%MQ,!%MJ'l!%NT&B3!&32G!&#;ViQ4j!%DC,B4!-sy:B4O6!&-r\!/C{Jk!%Nv5@<O3SB5!&,,Q!s=9!'h`V!%Nh'8I!,pt%SB6!tWM!%F=[!/?A'!sSB=!$`E+AZO2SB7!$Fv'!wu[!-ylUB!%Fx$!-ya,B8!w2I!v~%B7!&2^$B9!w@3B7Q=5O!&:\Q!w=:@G!tZBtQ5FQ!v`e!urK!u^%:SQ7tO3SB:!ur,B9!&:7g!&acW!&aIo:I!%TW>!|+V7y!z$0!t+<!'/z;!'/_<!'/D=!$fN8FO6SB!'5rRGO6SB!'5r<!'-M[4kQ=EO3SB=Q!'-BR!-~F'SB>!'08v6yQ=IO3SB?!tiT6!'0,a!v+%6!'0,H!tn%!v++!s$C!}K,!vO:!{EV!-Qb+!$pU$EQ12Q:wO1O1SB@O2SBAO3SBBQ4AQB9!uLI!-{S$!t#43PO1SBCO2SBD!#3q+!005%!$Xu~!$Xu3!#fN~!#fNA!s%%!01u+f8O3SBEQBE!-{S'O2!%Ub+!%U8&2{f<O2SBF!%U8/BG!'2G7<O2f6O2SBH!#UT'!#X-&!&/&+!#SR&^!-|s+BI!#Z&&r!#Y@'f=O2SBJ!-|w8!ta$KQ3:f<!sv'!sj+1XQ1vf7!#s_$BL!+,G$BM!t#,8O2SBN!&?t1!&mR1!'2q+!u\&:!#^\$BOQ!'3+&7!sX$HQ2afIQ2afJQ2afKQ2afLQ!%As$!$pw$;!&n;$BP!&mi-;!#[f$!sM-=!&n8$BQ!sM/!&/%'2bQBPf=!s?%BQ!sf%!s$A!vL$!%#e&8QB@O2!uw&9O2SBR!sr&R!sE&C!s\&BO!$^HW!$]|e!$Erx!x,%!/o>$SBS!#|p+8f?fMf!'x\+f7p,1Sf>fLfT!#|v-1f=fDf3fRf2fYp+032O!#m:$!$]z$!&@'~!&@'~!&@'[!yn/!%~t-!#7[$TQA!&-a%A\!sG3CO2SBU!y|$!#aq'A\!#bC+O2e!t',BTf0!so$f0Q!s[2f0!sZ,SBVO2Q!00a0kZSBW!'y^6!00='p+01FO6Q!sM,!'y[%g01lh!s:0f2QBC!'xnA!$-I%!#8y$:!#755!-b1,!-q^\!#<S[8IQBA!-qj1Q@~O7QA2!-~\[8LQ;v!-}O-E!$3W]!#;U$!vV5!#4q-2!yx$f1!%5U$f!+H1%8Of6O2Q8R!#4>E!#3f/f!+2f+Q2zf3!yi/X!-~G$BUO!#t:-f3!s0%f2p+027!%5C+!%3TdB!-ft&!%3IABC!+G7'!y}~!y}7@~!u>B!-o/,8IQ!#BG0!y}^;v!tFA!/+x$!-pA,!#QGN4B!tw$SBYQ!'}Y0!{/yf3!#4}$!{3%!#<_%!{/&f6!z2%4W!#=R$!%0r%!#62$Z!#@c%3!-E%$3!sa$!{WW4Q!{B$QBTf3!{B0!{@&3!{B3<[Q!'{u0?O!'{u,!s0$@!#6D+f1QB!#6C$n>!s6$wQ5Of2O1!%32$!ul'1f0!%3v-f2!'|71bQ3Gf0O!'{P%Q5`!'P&%!$8,'!#EJ'1FQ5Uf3!$7?%!}~%!s2%!#vm,!s:&!$7{/2zf4!$8Q$B[!#va$B[!$8,2!sH&!$8+/2z!/p+%SB!#;,%B\!#vU2!sH&!$7k+5Uf6!s9%!#vI/!s;'!sN+2zf7!s9$f7!#v<,!s:&!sG&8!s3+!$8O~!$8O[g01oVSB]!$C>&2o!+#a%A\O2SB!#y&%fSQA\O3SB_eQB_g020cQ1eQ2w!wQ%2OQ1!0?<%2O!s</2x!{]1!sH&1eO2SB`g021KSBag021g!sv%!0I;$0000i3[2HapB013[QB`QB!xx+!sz/13[g022K!#~g&!sJ&:!u3$b!s4&!#b\$c!s4'[!}A2-!s%EQ1s!s%IqQ!#uy1!#sa'7dO!&<8/3w!s/&!&xY'7iO3Q3!'tS$!#sx%Bd!#n3&!s/=!t<,j!#w7:>V!#w71Be!s~O!+TP&<x!&@=%!#vD>!'u2'7dQ=a!#nP+!tG&f!t5'!s/5e!sA=2!s8-!#q%H!#oi=<~f=!#o=,!&>V,!&=s$!#on,B3!&>$-6!&>$'!#=AC4!#D%U!#j{$!$Rc$|!#eO%g!#?M&!#<{B!t$E!#gc'!#<_I!s[$@<!#<Q-!tS_6yQ4j!#jX+@<!#?V'SBh!#?RY70Q==!#r[~!u0$!'z'78IO!'yu2Bi!tWZ!&BE_=2!'yj2!#kXZ>Q!'%$~!'%$&y!u:-~!#mah!#lQ;!+]o<!'O6?!#O6m!+]a$!/b;+=!#m/=!'y><!#lm<!'R^<!#ll<B!'{ERHO6SBj!s[RIO!'~CRJO6!'SQH!07:+!#g'~!#g'+!%@z-!$mL~!$mLA!s%8!#B/%!#K4%!#dq$k!#dq%lO2SBmQBcQ>q!#Bd/!#CZ$9QBJ!+}4$A7f?!#gr-9Q1XQ@Nf:!#He,!#ge'8!sC$Pf9!#ee0CQ!&}e/!1ej$=h!&}S/!#ex&!#MC$8!08`$9O2SBn!#e|&fH!#VB/9!&;8$:O2fI!#V>%D!#f:&Q>v!#f@/fMQ2afNQ2af!&%q&!t7%<!#fO%o!#f$-<O2SBpO!#fR0>!#fR%q!sP/>O!#fR,o!&~v%QBq!0:X+!s$=!si$G!ud%5[O2SBr!#f+~!#f+>!&~O6!s+$!$s-n!+f$'!$|e$Q2yQ2o!zc%f!vp$nQA[f;fBfOf!1V_+!&q|$fA!#R>3!0<@,Pf1f4f5f@fGf6fU!'#U$!#d|$:i3\7__sat!-p&$3\i3]!s7&!$M[$]i3^!s7&!$Mx$^i3_7heq_RLO!s7$_p!#fR+!$V@~!$V@~!0;A0U!#T3'[O2O2e!#U0']f2O1O6Q1=Q20fE!'W9$Q!s,%Y!%E#$O2!#T{%!+`j&7!#V2$fw!#Ui$4ei3`2W!w4%`!sB&v!#VL%Q6;Q<cg023<SBs!$p|$!,$c%SBtg024HSBu!s;+3SBvg025^!sP-!#5Z2!$q1~!$q1B!#H%F:!#FI'wO!$q^]SBx!up3!$qa'B!$~UL!~;&SBy!$qUI8p+02Dp+02H!#dSn7t!#dSB6;!%pk'Bzf<O7!yO%6oSB{!$W1%3!#YD$SB|O2SB!1hl$bQ37!+[=+2I!1]h%B~Q3!0^9$s!s/,!'`['2zf1!#gZ+Q2aQB!0b+%f1Q:\O!+uy+!zW&2SC0f0O2SC1!{H&zf1Q1v!1[:$!,=3+i3a3RH!#=x$aO2i3b3RLO!s5$bSC2O2SC3O2!#=v;!{BP!#B09@~!s@;ABQA2O7O7SC!0&&Z@}Q;vO7SC5!|fe!#D@:GQ6xO7SC!$lq,!$/y87!0%mX!$1%$!}^+!#h:FB:!#T;&tQ6zO3!16r1!s$$8!~L_pB!%PAK!#hY$aQAD!'nA$SC!-YW$}f6O2SC8Q2bQ4{f4O2SC9Q2aQ7@f9O2SC:Q3Nf!0qG&3T!#DW%4!#DW$C;!{M&<!#i7&QC<QB|O!%uA$O!%^a@!#i6CpB!+}q2!#_x$!|o%!t5$!'B_&nQ35!$g1$!#4X@1H!#4]2!%Qm%QB}eQ<cQB~QC3!#4j`7!1=R$!+hy,2IO1!#Q]'!#4z;B~!#4z&g028@SC=Q1sQC2f3QC=!#4;54!#bv$C!'E8%C?!#4A/4!#4A'!#4+'yf4!#4+$4!#4+-!#3}$Q1Xf3!#n;$C@!v#$X!t;/QC@!#v,,CA!t3&3!#dW$C!0+P&C0QC@O2SCC!tA&xf3Q1vQC@f3O2SCDO4SCEO2SCFO2SCGO2!zd'qQ!$UB$;m!&4y2CH!$ntM!#4s:@Q:J!#Og,:J!$n[I!tl%2af1!#Em%0!$$F%!s5&1!v/&I!{<49f!$4+&B!'y0$CJ!w]%BUO2SCKO2QC>f3O!139&<cQCAQCGQ5`!w3+!$g`+Xf4!wc&LQ!$g`-CL!$4|&2z!s3,!$g`-!s;&!$g`3Xf5!sx&M!y^&N!#k<$CN!sl&!sj'kQ!sI&!$g`3Xf6!sj&!#jB%CP!~g%CP!$g`3!sI&!$g`0Xf7!sg&Q!yu,!sZ'rQ!s<'!$g`/X!$4&%SCR!sD%CR!$g`-!s<'!sT+9!sT$!s;+!%M|~!%M|WuQAvQ!#pN/!#pC'T!#pC$CSeQCS!#U<7!#8?;!s%3!|n$=c!#ka2!+ck+aQ6cO3!+c]76b!#ml&!$aZ%CT!sn&!s/T!#kB8!#k2=4g!'&l/8!$\4+8Q<~!$[z54e!sW/SCU!sZ,of2Q7l!#kGH!#gyD!#f+E!#4;8!/ITH!$Sq~!$Sq66yQBD!%A,%!$Vb06t!/ICS!uo9!+7T~!+7TI=Q!+To$SCV!#aL3:J!#aFy!#a$~!#a$GBQ1sf4QAsO3Q!0r868O2SCW!0r81Q!+Sk&A!$GU1CRQ1XQBR!0rh2!+6-5!+6$1!+Se%!+SMD5!#_W$CX!#_,-5O!$G$27!#_T$C!+SJ%=X!#_M'CXf7!#:%%Y!s_%!#4g$!+S5/!s$1!+SC'!#F1Q!#_+@!#^fz>uQ36Q!$Et,QA[f8fMfV!$Eu2Lf1f=f3fRp+02n!%dk-!#]J~!#]J~!#]J3CAeQ<cQCBQCF!{r1!#I>1!0&t\!s=:!0'3P!$;&0@~!#|9KB!#}p+:Q!#}p$C[!#75+!#4[J!%NL6!$9^$2!$9^'1!$9^+!'Yj$!,HB$8[!#OQ%\O2!{u:!%6R+C?QCJ!$A>-4f3!/~Q'<cQCCQCE!wo~!wo6!v}?!$[y$!04E0!wdO!#UD&!w^%]!wr,!xa2!wofQ!#o<$0!$FX+!wo,Q1XQ1XQ:U!wp&^!s-&_QBZ!w{JKf4!$F=/!0'N+!%;L\BD!%\6+BY!#?/-!%;WJB!,H@$Xf0!$FM%!%;]+f0f4O1!ts'!sT'CD!%;`'BC!s+$!#_d%5!$O@+f2Q1vQCLf4!sx$!%;f&4!s$1QBve!sX%3QQ!1Jw$BtQBv!#LH'!0BO':!0~O/C0!|P$F!1b5'!{N'!0Ax~!0Ax0X!zN&`!{C0SCa!sdB!0Ap,C`!sj$!#E_4!0Ae`C\!,T}/C!#d[$O2!0A\?f!0L<9p+02:!zf'O!#n51g028ZSCb!#mB,CceQCc!w~,!%bA$AXO2SCd!0G?1Cd!s?&e!x<$G!x<%Gf!0LG~!0LG9X!%eW$Cf!x<2g!x<Nf!sj$!x<s1vQ8[!%ez$Ch!xG1h!&[\%!xG\;!xG;QCbfy!wf&3SCieQCi!#G+2!#rR~!#rR_!#gr$!%jj'!#g%_!uj2!%e/-3TQ1vQBk!wb&j!#ec9!#e]=!#r\I:p+02Fp+02J!1u=+bg029^QCdO2SCkeQCkg02;1SCl!#a_&!s@$mQ!0Vk$!#a~$nQ!#9_]:S!#ki1!#9TB2bQANQ1XQAN!#;q%o!vB$!%N,-O3Q3NQCmQCnO2g02;KQ!-|f%!/ca&lQ1!/gI0eO!/gI-Q:P!0f|$Q1IQ3lO1!sm$<P!s_$!#h5B!#36V!$CL$!,&\$lO2SC!1}{+!s^?CpQ5F!#i+,<O3SCq!#33+!#i+:!#b3'3!'h$%3l!#vX%!#aH$!~_$!#iO&!1wb'!0CG$!v5':ZO1O2!vX,e!vB$=\!sB+1Q<Jg02>\SCsf}O1Q2ag02@3SCt!s5&Q!#~g$}Q9!/^x&2dO1O1SCu!/5<$!sF'1!1nA:1Q9HO1SCvO!,`D2CwQ!sl'!%Si$}!&wl;!sd7xQAZ!sdD!0>z0!0>]$!s$5SCy!ss3p,1SQ3>!s:$g02AISCz!t4&!$S%$B!v-'J!sh%{g02BLSC|Q1sp,4lensO2SC}O7Q!2n]$}O!#Rx1f:O3Q!w?&>yQ!t-%~!t-,C{QC}O7SC~!sh&~O2SD0Q>y!ts&~!ts+SD!ws$C~QD0O2SD2!sK-Q!uS&SD3Q2aQD1QD2O2SD4!sJ0!vl%SD5!sJ$3QD4O2SD6Q>y!xQ&~Q!wv&SD7!sJ$5QD6O2SD8!sJ/9I!sJ&9!sJ$7QD8O2SD:!uW$tf!03R%D9QD:O2SD;!s>$s!s>'!sH&D;O2f;!#cT3D0p,3HMS!-0a$p+01@p+01DQ:\!|7$7!#3I'7E!&Lv~!&Lv~!&Lvs!$-w$!#_^]!#_L;SD<!uLC!&Ly,!#R?/!#[<H!#[&;SD=!&L|Xk!&L|~!&L|_Bb!&?O~!&?OX!$30b4A!$30E!#;'%7O2SD>!/t8~!/t8_D>e!#3X~!#3Xl!0^1P!#_d<!s@9!$4=<!xzA=!$0p/SD!$R;;A2!#\oQ!$tDB!#a`/=!2HT-SD@O7Q6x!$Q>5!#CW@]Q5FQ!#CI+!#\lTB!$2}H!#au$!$3#%2bf1!2AS$2af4!s8$af5Q8o!%7O$!s$'Q3:QC_QCr!#]/B!#6S4!$&6$8DQ<0O2SDAQ34Q<1!#i{$!#6W%!#Ke0k!#K[&!|8-!}d~!}dN3:QC0!u{$!#6S~!#6Sy!#Kb\!,US'DB!sVD!{%0!#KLE2OO2SDC!$r]%!#KD$SDD!#7W~!#7W`Def6!'^G$f4!#7a~!#7ae!~]9!s%6!$,:0!+nC+c!2ZD'!$qu3!$,_'!1YB/bO3O3SDEO!$qx,DF!t/&!s/>!$-^-!%lR:aQ!,i'6!s{9!$-5S6o!$-57<~!1Yg-!-IT-g!$re+l!0R-/DGO!0Qz~!0Qz5u!0QgP!-I}[!$+=V!#=$<!,eT=!sW:;QD@!$j'<;!,?5;!$,5<!%Z0=!,=c~!,=c0!u|;!,_s\x!%XL$DHQ!,_hSx!#7a,!tfs4k!%XI$DI!tf1!%Y_$!s}VD!%ZP0!sSBI!uW2!s$A!}>I!#cI$!$OI+!$3R~!$3RP!#8XX!+'o0CW!,`J-!$l?+!+&D&37f8O2SDJf4O2SDK!$2{-!,B5'!$JU$!#E8&!0dY$af=Q2bf2Q4wO!$2B%:MQ!$3O%!$3;%!$3U5fCQ!$2/?2bQBk!%2a3!$2'~!$2'8!$i_8!#Ft+f5f<!$1l+4p,1S!#Vb'!#VX,:!#VZ&!1P2@!$ga~!$gaC7E!w6$ef;f5f3f2fwfsfofkfgp,3FpIOLg02C^SD!3RB%!#ra'DMQ!s:+!#x9&DNQ6;g02D`!s?1!x0%SDO!-j,N1IQ:Xp+01E!/vM01!#`[&f!0GN%DP!/vU,g02F;SDQ!0FH&:]O3SDR!sF+Q!sA%P!-~R%SDS!{7$!0B:02FeO!0B7%DT!s^&!04''Kf!-y76g02H@SDU!0?E$C0g02IESDVQ2O!#?<$W!tQ$!0BP3!$jE&DXQ2X!#{_&O3SDY!uq$!0%_&!&=h$0!sG&4SDZQ!-tO31!-}X/!0AP2\!sg$O2SD[!}-3i3c4me!0@H%cO2i3d5regs!s7%d!}D7Q!1@u1!y+$!1@O;Cd!#yC%!0YA~!0YA7:Q!#}]$D\!#TDV!t{+!-M#'Ch!#SF<f!-Lu;@!-H8'2bQ3D!v-$eQ1wp+01P!0Yj4Ce!0YW~!0YW;AL!vJ&]Q!-KtoQ:U!#{X$D^!s-&_!-KxY!vf0CeQ1X!%Zs%2SD`!vq0O8QDMf1!{w$DNQ!#4$QJ!#4$%!38a%!#3g&!#3M$!#38'!~y5L!~y8Q!~Z+!~3%F!~3'!}{8G!}{>!}q5!}i'!}`7!}Z3!$vf$!}Z;:\!}Z~!}Z:!$AIX!}L6\!}LWB!-R^+!yM$R!}@60!}@~!}@7C!}2mC!|t[!v66O8QDN!|]'!|ZQK!|Z&G!|ZRM!|ZHG!|Z@H!|Zf!#@`$JI!|Y7!1JW18u!%gkAQp+02U!1GR,p+01U!z5/!1G6O8{Q90Q91Q93Q94Q96Q97Q98Q99Q!1D31!'`T~!'`TD!'BcL9;Q9=Q9>Q9?Q9@Q9AQ9BQ9CQ9DQ!1CT19JQ9MQ9NQ9OQ9PQ9QQ9RQ9SQ9TQ!1?s19VQ9YQ9ZQ9[Q9\Q9]Q9^Q9_Q9`Q!1=019bQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ!1:N19nQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9xQ!17l15`p+01!$kh$!$m5'p!3&X$!$m,+!s7%!$m/'!s5/!$m1,!s=,!$m31p+01!&PV$SD!+vV%DaQ!$m'1!sK,!$m,1p+01!$k~$SDb!#ND$Db!$l}2!sK,!$m#-!~}$Q!$lw4!s>-!$ly,p+01S!s<$!s0$!$ls,!s@,!sP,T!s6+!#eQv!'gVR9zQ9{Q9|Q9}!$lp%!'gV$:1Q:3Q:4Q:6Q:7Q:9Q::Q:;Q:<Q:=p+01F!+s?$D!ww,p+01!,$b$!s0$!%br%SDdp!y@$!sU%e!sU0I!sU+!,\U&SDfp+01V!sU&g!sU0Q!sU+Q!sU+hp+01^Q!1<c/p+01YO2SDi!sU&Y!1DY&+01f!t%&j!sU0aO2SDk!sU&!+}R&SDlp+026Q6U!$8&,p+03>!#LO&QBu!s6/3!xH%!s%/!1:2C41!19Q>!s6&!2@N'ef5Q:C!$O}'!#fM~!#fM1!uD$!+pt'2vO2SDm!19LR!&tg~!#^8$!17x<2uO2SDn!$m[;!16Oa:Nf0fBp+01efA!#;c'1dfGf!z7$jp+04B!14H&i3e3MSPpB213e!s9$!&&g?!'c7/i!s+$!'cs$ki3f3H5!%?g$fi3g3H5!t~$3gi3h3H6!s@%hi3i3H6!s@%ii3j3H7!s@%ji3k3r!2X@$3ki3l3q!s3&li3m3H7!s3%mi3n3H7!%Dc$ni3o3H7!%E%$o!sm'p3H6!104$pi3q3r!2Y/$3qi3r3q!s3&ri3s3H6!'85$si3t3H6!'dx$ti3u3H6!'e3$u!tv'v3H6!wK$3vi3w3r!2Yv$3wi3x3q!s3&xi3y3H6!tv%yi3z3H6!t<%zi3{3H6!sM%{!s+$hi3|3H5!tv%|i3}3r!2\`$3}i3~3q!s3&~i403H5!tv$40i413H5!tv$41i423H5!tv$!16{$3gi433H5!tv$43i442r!t-$44i452q!s2%5i463H5!tt$46i473H5!se$47i483H5!tt$!18|$3fi493H4!s`%!yH%l!s+$m!s+$n!s+$!w?$!195&!s+$!2[r$r!s+$!1'<$!3W`$!vm$!18e&!s+$w!s+$x!s+$y!s+$z!s+$!vC$!18=&!s+$}!s+$!'jB~!'jB~!'jB~!'jB/!#Ft6:OQ:P!s?7!#QT'A!#QT'QA]QAaQAbQAdQAeQAgQAhQAiQAjQ!&qP1!#GFL!+%F~!+%Fn!#Gp~!#Gp~!#GplU!#F#%o!#Gs/V!#Gs2V!#Gs0V!#Gs1SDp!#Gv%!s@%SDq!#Gy5W!sB&r!#Gy%r!#Gy/SDs!#G|%!sN't!#H#5X!sB&u!#H#%u!#H#/SDv!#H&%!sN'w!#H,2Y!#H,2SDx!#H0%!sA%SDy!#H32Z!#H3'Z!s\,z!sw&!sC%SD{!sV,[!s9&!$-g{!#H<~!#H<'QDcQDdQDeQDfQDgQ!#Fq&!#FE$}Q2aQ!#Fg,!#F8&~p+01f!1[5$E0!sK$!#F]+!1[1%E1p+01nQAtO1SE2!#G7/iO2SE3!sX&i!y8&SE4p+02>!1^^$E5!#G:/F!#G:1F!#G:+SE6!$1gV!32,'!31z/^O3O3SE7!%81/d!&pb%!&xB0;nQ3vO3!$1%2!$2B-E7!$0T+!0pY%!$0u+!$0g=!%76$!%|&-!s2+!,<K<!#IT+7l!$1D$!$1P-!$1\3!#Is2!$2'$!s1$<~!sX/!s$'SE8!#J0~1!&jU6!,;~+FO!1\S&SE!-GlM!s=9!%xYJ@9!%xY5DmO3Q@6!%z2-E:!$2|]!$'F?n!%;+~!%;+:!#re$@9!'B>$7tO3SE;!&h&/Dn!%;/e!%:m?!w]@6!&mC07O7SE<!tUZ!t8@!272$@!&^f'=;!wIE!1_^J!#l=$!&_j'O!%vi|!$/u6!$/?O!$u?$Wf3O2SE=!$/B45Q1XQDJf6!#>l,E>!$/8$3:f7!#??&!%;d'!&[~$Aq!%u52!%;_%=!#99%?!#9+%!3/B$2O2f8!,0g%=V!s>&7!&CB$B!+'b4!s+A!$/>g!#p6$54Q52!#:{+lO2fC!2WZ$lfP!$-Z-Bp+01m!s5%fHfV!&DD$2p+03Vp+04Fp+04JOC!xY$!#L5$!#Tl_!sh$!#LY$!#M1$!#Ma$!sJ$3ji4:3H7!yn$4:i4;3r!3-=$4;i4<3q!s3&<i4=3H7!#Qb$=i4>3H7!#Qb$>i4?3H7!#Qb$?!sm'@3H7!s`%@!t5$!tS%l!s+$m!s+$n!s+$!#U/%!s+$p!s+$q!s+$r!s+$s!s+$t!s+$!#T]%!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#T3%!s+$|!s+$}!s+$~pB21!1e3$!1cK$!#Sa&!s2$!#S;$!u&%!v+%!uI%!u\%!#S9%!s2$!#S2~!#S2~!#S2~!#S2~!#S2k!#Rq$!%[V'1XQC0Q1EQ2eO1SE@O2SEA!#IE$EBO2SEC!#z`,Q5`Q!sD&!%\Y+EAQ1XQECQ2z!sC'SED!%\B0!s[+!#M:,E!,hE$QED!#M,/Q5k!sU,!#L},!sU$2bQED!%[p3!sU+!#L4&EB!%[^1!sH5DQE!1>+'QE!s:'!#UK~!#UK~!#UK~!#UK~!#UK~pQ1sQDoQDpQDqQDsQDtQDvQDwQDxQDyQDzQ!#Qz$!#Qm~!#Qm~!#Qm;QD}QD~QE0QE1QE2QE4QE5Q!#P%X<uQ;m!2+f/!/Es,!s/%:>Q4`!#OA&!#O~0<z!#O~-!$[B+!sL'!,g2'!2-6+`Q4]!$Yj0!#P<<!#ND~!#ND$iQ4jQ!#M{M!#Ll[!tUAKQ4AQD!$1L&!/yU$!#Ll~!#Ll'!s+$E;Q7tO3!%3&%E@O2!%a,74BO3SEE!#M#P!#Kr[=;!#QfD!&f49!#Kr`EE!$5y1!#Kr~!#Kr`2Q!#Kh,E>!#<j'f7O2SEFf:!'$c2XQBMQ37O2!xT$Q1XQAo!#K^/E!$S\&bf8Q1vf6!-?,+!#KM$A!'%T&8!&go=!#KU~!#KU,4!#KU%!#_B$!']g$!#KU;!#y>'m!#KU~!#KUHpB214!t4$4;!s+$<!s+$=!s+$>!s+$?!sJ-!#J|~!#J|~!#J|~!#J|~!#J|~!#J|~!#J|{O;p!%X?$D!+aa$1!$C$OL!$C$%H!$C$QN!$C$GH!$C$?I!$C$_!u]PM!u]&I!u]11!$[\+!1oM+EG!sA2!1p9+EH!v/<O!v/HI!v/@J!v/^!v,O36!0JK,35!0O\E!w'HO!w'&K!w'1!vn%!vY>Q!vYHK!vY@L!vYX!uLGP!uL&L!$bh02!$bh1!yg2!1kb7!s>$!1D8/!v-/!1j/'R!v-HL!v-@M!v-V!yYP:!yY/9!yYF!w&?R!w&&N!w&14!w&A4!w&:4!w&>!1h4&T!w&HN!w&@O!w&P!uu>S!uu&O!uu15!uu+1!uu75!uu:5!uu>!1e~&U!uu:U!1dd$C0Q!$i4'!v/0O!1f;&!$hb$1!$hb&!v<6!0[a/!1f82\Q!17N%!vA1!z?O>!z?/=!z?E!wB:U!wB&Q!wB1!%O\'!1eS5DQ!1dv8!s>$!wB=!1cC&X!wB<4!wB@R!1cX&!wB%4!wB>S!wB0J!wB64!z]7!u=+9!uU:9!uU>KQ!23,6DU!1_@$!uL<S!1`o&!uL%5!uL>T!uL0L!uL65!yf^B!yf/A!#5#E!v3';!vK:<!vK>MQ!2$O6DU!1\W$!vK<V!1^-&!vK%8!vK2:tQ!1]m2!v5$8!xY>=!tt>OQ!1}+6DU!1Y]$!tt<W!1[4&!tt%9!tt2;>Q!1Zs2!tt$9!x%\F!x%/E!x%N?!us>QQ!1tu6DU!1Vc$!us<Z!1X:&!us%<!us3BQ!1Wy2!us$<!wg3!tZ/!1U:'a!#3A;=!tc@[!1UR&!tc%=!|s>\!|s/21!ty6=!wlZJ!wl/I!wlE!ux0WQ!1rL6DU!1QX$!uo<^!1S/&!uo%@!uo>_!#3d/S!uo6@!wh1DU!1Ni$!tK<_!1PC&!tK%A!tK>`!tK0U!tK6A!w:XN!w:/M!w:EDUfC!uJ@b!1MT&!5XH&!uJ=c!uJ0V!uJ6D!vm/!t1+c!1Jm&!t1%E!t1>d!t10!1Jj1]!vLTR!vL/!5A6E!u%+efG!u%/H!u%>g!u%0X!v46H!v2,!su%I!su>h!su0Y!su6I!u}TV!u}/!5C$F!tt$K!tt>k!tt0Z!tt6L!xu+!s`1l!s`0[!s`6M!uTR!2?M-3!5DIE1=Q!1Zw-Q!0zz;!t\$P!$cb$;]QDYf0O2SEIg02K`!0[uO3Cg02M4SEJQ7Ef1!#zaM!+[<~!+[<~!+[<~!+[<~!+[<V!-#%$!+[1~!+[1tSEK!x4`!+[45vf5!&mn$EL!+[6~!+[6dSEMf!+k8s3d!,4G~!,4G~!,4G9!4<Z$3SENe!%{l~!%{l~!%{ls!#}{@sQ4AQ:S!~e&SEOO!%|Ay!uvC!%|>&4r!2rL0!}&I!%li>!%|;T3!0v>~!0v>f7E!0v6$5!0r-4EIQ!0r-L<`!&At+<CO2!0r&+2aQ<<!sX&!sE$8^O2SEPQ2bQ8!s\$!#b'%N!&BZ'7K!&3l,1Q!4{n,EQO2SE!'}c%!sP3!sS%YO1SE!5g9'SETO2SE!#aW$2!t3>!sY/VO2SEW!t3<!t6%X!&52/EXO2SEY!#a;0SEZO2SE[O2SE\O2SE]O2SE^!yl$!0w3&<I!#HC$20fRflf!$+E$I!0s/%E]f2!'9J%!0s45RO1QC=!#DYL_!#DY-^!#DY?fW!t$$!swB!2Ow-3!2Ow1XQ!5fr'O4Q3of0fXO!t-'2fSQ<c!s};!2VW-3!2VW%E_!t$+WQ3mfS!s=&`!t'%SfWO2g02NF!sx,!sY,p+025!#dG$2!#hJ$QE`p+01mQ5MQ1=!#dK&Q1=!tb:26!se&2!u\2f0f!1AK$!&TI%=fOQ3mg02ORO6O7!#UL+!%SW$1Q!2nf+Ea!s>,2Q2T!s>+bQ5!595+29!$U5$c!s8$B!59%%Cp+03d!&i;&012=SEd!s]/3a!s]%eQ!s>2c!s>%fQEdQ4PQ1=QEfO2QEep+03Of3!z'$6QEcp+01I!2pO$O6!1Xh$!s`$gfG!3wl%6i4A2E!tN$4Ai4B2E!xL$4Bi4C2E1!s2$Ci4D1k!s1$D!v'&EaQE!'lr$=QEgQEf!#XW,!#7P/4Dg02PnSEh!zH&1p!{u&3SEiQ1sQ;]f4f0O2Q;a!#L'-SEj!#8[$g02R3SEk!#8l'!#Bt%!&>D$8f4f3!sx&7SElQ2bp,1Sf5O2SEm!~[%f6Q1df5!,{L$Q3?O2SEnQ2bQ5Pf5O1f6O2SEog02RRf=f<f;f8f7f6f5!t&$:!ts&>f0O2f;!~%%Q;a!#:R2!$@w$!4'-'B!4&s0Ep!$hb74ef2Q6m!5NM$!5NCD!$<RGi!$<1%4=Q6v!tK%qQ4AQD!59|&!#JkC!#JI?xQ!&c2/!srC!/Wv[!%j8'!$fEA!%k:$B!$=-5!/YA\!&X,'Er!$=SAq!tL2!#MB^!yh3!z{%1Q1df!/WL$2Q=jO2Q2bf5f!#;P+2!0&}&!0'S$>!&ej$!sE+3f4O2SE!su'4!{r%6O!&f6%O2!#LERf0!|p$9f;f<f3f5f6f1!&/H&i4E2HFpB214E!#;3-f!#Ci&!&6u,!&k%E!$GrB!1@r-!{;`7!{;9:!+2@KSEt!w|+!#3%%!'~S$!w|$!+1a;SEu!vm+3p+02k!-4~'!#G<4!-G:4!#3J+!%~-+Ev!$tw'6m!0hi/Ew!#3ghB!#3g&i!+ZX$3SE!~s%!$I6$v!%x<$Ey!w`gEyQ!'ge/!$ISX!&;CB!4K[%>!x-$mO2SEz!#3V5!tv@!ux$!&;3,!#MPc!xn5!}w%0Q1d!0/L$O2!'A'$3>O2SE{!z1%=jf5O2Q!1Ei$bf6!uF$!~~+3Q1df4!'$X%Cr!~[U!s+$9f0Q2k!%Uh-1Sf6f8f9!$Ff$gp+03O!%A$&O>!uH$]!s+$^!s+$_!s+$`i4F1fpB014Fi4G1n!s1$Gi4H1w!s1$Hi4I2sd!s2$!#[<$N!s2$Ei4J2AG!s2$!',v$Ai4K1m!s7$Ki4L2F'!s2$LQ!#?^'EiQ!#?8&Q!#?34ElQEmQEnQEo!#??%!#>C,O7!vD8!#@p&F!s+$G!s+$H!s+$!#ZD$N!sP33!v\$4K!s+$!ti7!tf%!1_d$6!#@c%5SE|!#@c&3O2SE}!#7o'5Pf3O1!#@a'~g02T3SF0f:f9f8!#@M%2f7Q!#@O$;f0O2Q>|!#@J2!#@%341f1Q;sO4SF1!#?wh4=O3SF2!#3'+7!#3'%F3!#7egv!#?z~!#?z-!4X2HF3!#?zQ!#?MB!vY&!#?MbQ!#3T4!0;u$F4Q!#3F%f4!#?@/5!#3@$CX!#?9+!#?0+f5!#?%T!#;4$Q5Pf8O1f9f3f4f5f1O!3Vz$:!#>x4QEtQ!#;k'6!#3f$i!#;k:!#;h3Ev!#H#%SF5!#;Ah4iO3SF6!{1,4=!{1&7!{1gF7Q4AQ6!#;6aA2!t4A6!|?$!#;'S!um%!#;'f!#:}3!#:z%f1!#:s$2!#:s$F8!z>%E{!+Db/5!#:s1!sC$!#:lU!#:f6!#O{'!&xO$ep+03M!#F]&!$QO$!#:c2M1vpB014M!s+$!#nc$R!s2$!{0$!#:A&!s2$Kp!#:6:!#8K$E|QE}QE~!#8T%!#7l%O5!#9r9M!#9l+3R!#9fA1sQ;^Q<JQ;aQ;iQ>y!1Rm%w!#F-$SF9O3!#]90!sY&!#TG0!s;$!1Ra$aQ<>Q>yQ<4Q<?!sw&<@Q!so%!sq6l!sq6!1Ro%aQ<E!sq'F!sq'G!sq<<B!sq6!#_Y%aQE[!sq&E\!sq&E]Q=t!sq9EI!sq2f5!#`\%8fZfBf0!&m~1f5!-VL$3cp!'_p%1Hf1!sK52Zp+03e!sP'3Qf2!sK5!0LM'!sO%Xf3!sJ2p,3Gc!&x0$!&z4Y!'<j-!+m9+bO2O3SF!&zJNf0!#EU%bO2SF;!||$127!#7A$!'4r&SF<!t{`!tu$F:!#K$&o!t~&C{O2O3!-a+-4B!#6u%=!u9NQ1XQF;Q1dQ1e!sz%2!uJ%!#3t$>!uJ;?!'Wy+r!'Wy$F@eQF@!&fxao!uE$o!u7B!u-$eQ1e!&ze+SF!-qt$_SFBO>QF<QF?Q!s1>!#FQ$Z!&v03f6!{Q&9f[fCf1Q1]!&wY/!s%+9!6Y&,SFCQ!&wc&workO2SFDf6!{|&d!su$!#bW$2!sv,FCQ!sK$!{|%f!sP'3Rf3!sK5!{|,!sO$Yf4!sJ2!{|$w!{|u\!{|%E!{|W\O2SFF!yX;G!{|fE!{|3FC!{|,!{nUF!{n&!sl$2Q!{d=H!{d,s!{d&IeQFIQ!zD,JO>QFGQFHQ!s1>!zD%[!x:2O7f7!zD&:f\fDf2!6bH<!6Vj0SFKO2SFLQ1nQ2D!#rh/!s/,`!sX/O1SFM!z{'3tblO2SFNf7!zz&ep!'2k%1Jf3Q!t#+FMQ!sK$!zz%g!#7T'Sf4!sK5!zz,!sO$Zf5!sJ2!zz$t!zztFK!zz%O!zzV!vf%P!xn;Q!zzfO!zz'!|w%nO2SFR!u1'M!{,_P!{,$n!sl%!{,?S!{,,t!{,&TeQFT!#7k`FR!u,$R!#7kFn!uo$!&g1-3_SFUO>QFQQFSQ!s1>!|J%\!yb2!|J-;f]fEf3Q2LQ2H!v7$L!v7%p,2nxO2O2SFV!{P+f!sY$p+01Kf4!sZ&!sE$!{J%h!#6z'Tf5!sE/!{D,!sI$[f6!sD+!{>$np,3GpbQ!,&S&p,2pb!~-'8W!za%W!sB61EQ3AO1SF!&Ie$FYO2SFZQ3NQFWQFY!#XP%Q2LO2SF[f0QFW!|Qn7{O3SF\!|IV2!|I$]!z29QF[eSF!#JL$!$L}$FYQ!s6/n20!-X]$0021100!-W'$i4N1opB214NSF_!vp&!v'1Q1XQ2LQ5P!5FJ$F`!#[L&Fa!v:%!{Q+x!{Q&beSFcQFb!~&f\Q6z!}d[]!+<@$!}\;!{z%QFaeSFd!vV2d!vV61!vV/!vQ'eO;QF_Q!s-8!2I#&!zt'O5f8!|P&<f^fFf4!zU%2Dp,4bitsf8!|A&g!sJ$p+01Lf5!sK5!|G%i!#8G'Uf6!sK5!|M,!sO$\f7!sJ2!|S$p!xa8p!2<X'2SFf!{h,sQ!+#G,!#pbej!{},!4sB,!$8OI!'\w0SFg!#UvH!u?&!zp%1!|h%!#34$!#p]$2O2SFh!#U$4f0!v0$p,1Sf1O3SFi!}/'fe!yT1!vH~!#<r,XO2SFj!vS5!u~_!#5h$Q!uu7Q!uf9!#3\8!|+'k!#3W:!zI%5PQ2D!#g|+Fl!#3V1y!#3V%meSFnQFm!u%'!&IyS!y_D!v}+i!zGV!w_'FR!#PC/i!#PC%!#N2&SFp!w`V0Q1Xf1!z`,!s5%1nO2QF8O2SFq!zi9!}w&f2O3SFr!#5H0l!zo2!v{~!v{2!zo8!v5^!zo'!u{6Q!ul?!zuAsO;QFkQ!s-8!#7{$^!#6J1O5QF0!#8&%=f_Q2?Q2HQ2LQF0!#7y%h!sA$!s?0!#7m$j!sD$!s?+p+03!s>$VQ1sQ;lp+01@!#}|%!0MW'?1!$&O&!0?8'1XQ2?QF`O2SFt!#jH$SFu!//n$!0K%$?6Q?9!s^&7!s^+Ft!0z~%Fv!//q$!0H>$??Q?!0yb+!sS-!0yb$Fw!//t$!0Ew$?HQ!0Dd,!sS-!0Dd$Fx!//w$!0CQ$?X!//w-!sS-!0BP$Fyf0Q?^Q?_!~f+p!&HJ$!~i$zeQFz!zi]!0c8d!#}O%>O2SF{O3SF|!~=+}!#3-G!si':xO2SF~O!#qvR!t5IF|!#Ao'!#r%/!|wGSG!$/h'!wl$!|z&!uj$G1!#j%'!2=e$!+W#$!$Fg,f2!sP&!#jS'QG!+X&$!$F'$!}`5SG3f!'c^-fHf2O3!}s/pB013NSG!'ms$U!-vF&!-x-~!-x-vQ3NQ!2AM$Ft!v'%SG5!#4D$!#gK%!$Pq2!+YA~!+YAe!#;A+{O3SG!,h^+O!'e{w2OQ!6\|$>!#xWO!'ewO3<p+03Hp+03L!#qA&SG7!#?{+w!#48$G8eQG8!t|-!#LV=!w1:!-7[OG6!~/+!'E}P!vv4!-7['G!0J&$!'E/8!vS,!-7[52M!#{\'!#VW$G9O;p+01!-V1$Bf~!#:P&!/CE,!#:+&!/Bt-!#9k&!/B^-!#9R&!/BH-!#99&!/B2-Fy!/At$!~t~!~t~!~t-!~b2QG7QG9O;fGQ1sQEIf?!vk&E^Q!/xEM`!0dR,!#eL$!/xL%2aQ?!/x&&!sE$8^!#7P$8`f!$v9'!sB'!$XJ&EU!$C//2Q!$WV&EYf!$W$,!s$'SG:!x^+2!/yNF`!0dt,!t|%>!tZ+?4!t`,5!t|/5!t|15!t|/5!t|-5!t|/5!t|7;!t6$!/zWC`!0e>,!tt&7!tt+8!tX,6!tt/6!tt16!tt/6!tt-6!tt/6!tr5<!|<+2!/{`@`!0eF,!tt&=!tt+=!tX,9!tt/9!tt19!tt/9!tt-9!tt/9!tt5!t-$!/|i>`!0ej,!tl&A!tl+A!tP,:!tl/:!tl1:!tl/:!tl-:!tl/:!tj3>!#3b'2!/}r:`!0f+,!tl&F!tl+F!tP,=!tl/=!tl1=!tl/!0i]-=!tl/=!tl3!vL$!/~{8`!0fV,!td%!0#&%2aQ?L!tH,>!td/>!td1>!td/>!td->!td/>!tb1@!#6x'!td&!0$+-`!0f],!td&R!td+S!tH,A!td/A!td1A!td/!0k_-A!td/A!td1!y<'!0%5/`!0g/,!t\&!0%<$GB!t_$Y!tC,B!t_/B!t_1B!t_/B!t_-B!t_/B!t]/C!#:%$!0&A2`!0gC,!t_&!0&H$G!z8$?_!tC,E!t_/E!t_1E!t_/E!t_-E!t_/E!t_/E!sd,F!0hA-!&HE$G!{,-F!tG/F!tG1F!tG/F!tG-F!tG/F!tE,G!sF&G!#O<-GO!/X5$!sA%H!t]/!65`$G!0o:,I!t]/I!t]1I!t]/I!t]-I!t]/I!t],I!#PO/!,LB%GJeQGJQG0Q!#K;2L!+aV+!#@c$i4O3_H4pB014!+s#$N!#>/G!#?o+1!#?o~!#?o~!#?o0!#XB%!#W|+!#X<->!30u,p+01FfH!#@E%@!#@E2G:!wx&3!xU+1XQ8^!#W\$GKf!/`I,!#=$'G<!s[&7!s[+GK!/`I-!#9h'G>!sP&;!sP/!/`I,!#6`'G@!sP&?!sP/!/`I,!#3h$GBQGC!sP&C!sP/C!sP&GDQ!|z%GFQ!{d-!sP-!{d'GHQGI!{2,J!{N/J!zm%!#7m,J!{Q/J!{Q-J!{Q/J!{O'!#Yq&K!tH/KO!}-/L!t?/L!s]%N!t?,M!t?/M!t?-M!t?/M!t?'O!|h0X!|h&PeQGPQ!#Z9~!#Z9A8aO3SG!4q/&SGR!#Z-I8c!#Y{S!t&IGQ!#Y{\Q!#Yx58]O2SG!1#m%!s8%_!#Yx38d!|i,d!#Yn?!#5V0P!#5V4P3_H5pB014P!#5VL4O!#5|~!#5|~!#5|I3NQ!%#4$G!'Jm$2!#Z`~!#Z`~!#Z`/!|K%T!#Z`~!#Z`,!{0%U!#Zc{=p+03Ip!$L~-QFcQFb!#ZO~!#ZO1T!~[$SGV!#ZRoS!,5w$GW!#ZUVN!#ZU0O;Q;\Q1sQ6TQ56g02USSGXg02Vag02X!u=$!6}<%O1SGYQGX!3D/'!,+F$1dQ1e!#UW$SGZQ2B!$:O$f0f2O3SG[O!0c]$R!&Gj%2OQ!$ak'dQ!sW$f0!sJ%2>g02YNfcQ:\Q2{!whC!wF?C]!&\S,!$Hm,6qO3O3SG!$0JL1B!s+$XQCo!&29$!s1%!$?r$2{O2SG]!%[X%!-mM5C0!vD&G!{T$^!+Xv'C!xB$DUfeQ:\f!%UB,!v#%fPQG^!-mN,BxQ!,=sJ!0]%$Lp+03P!,=sk4AQ6q!vRB!~;&2{O!,{H1Q!|y~sQG\!+'>T!|k73:!xI$^!wq$!|hWP!-tt'1f0O9!{m%QGYf1O3SG_g02ZlSG`f1O1O6g02\N!+D=%p,2l!5Q%$SGag02]i!s?2!x,DDB!w[<DC!+J''4SGbO6i4Q2HipB014Qi4R1!s1%R!$=I%a!~1$eQ2BQ2{!u9'aO2SGcO7SGdeQGdg02_FfbffQ!2tl%=Q1Cff!4AX9fQ57O2SGeQ1NO3SGf!sD2!4u'%P!4qb$GgO2SGh!8HH-SGi!sw3:O2SGjQ!7Dq'SGk!s|9W!s|&lO2SGmQ1^O3SGn!sR9!4t\%GoO2SGpQ1fO3SGq!sR2;8O2SGr!&,~$Gs!sp9h!sp&tO2SGuQ1jO3SGv!sR9k!sR&wO2SGx!8EF1SGy!tK0<O2SGz!&/0$G{O2SG|O2SG}O2SG~O2SH0O2SH1O2SH2O2SH3O2fVQ<cQGfQH!7IY/3n!w]$Q58p+03iQGef>Q57Q59!s%%O4O6!s_$iQH2!s_2GgO!7J+1!wr+!|f$=!$$]$Ghf>QGg!sy5kQH1!tZ3:O2Q5;p+03gQGjf>!7JZ$!s_2nQH0!tZ3l!tZ2^!tS/fQGmf>QGl!sr5qQG~!sr3o!sr2f!sr/eQGpf>QGo!sr5sQG}!%;G/!4?>%!sr-:]!sr-1`QGrfRQ;8!7M6&<cQGvQG|!t`3t!t`2j!t`/dQGuf>QGt!t`5yQG{!sr3w!w|5!z$,!s|,cQGxf>QGw!s|1!uU2<!uU2[!uU/XQGzfRQ;<!uU&!+lT2O4g02`aQ7E!%_p/!$;a%p,2lo!tj'!sJ$!8O&&ffO9e!uM2!|U&F!|U%H4!u[5!t,%!uY/j!|]%H4O2f>QH4!u`@6!sx3!#=?$!ue-d!}T&6O2fRQ;6!xC'!so2:!vQ2!yt/1\!sj&:!sj%:!sj6!uc,!8,x%H5!ti2!8P4$H5!%BA+p+03b!ud&5!ud%5!ud<!t/,n!t/&6!t/96!t/1a!t/&6!t/%6!t/5!0?^&:\!0?^,H!$H7$!#5k$!3/{%7FQEQO2SH8!3/p+OQ:yO1SH9!sG'VO2SH:O3SH;O!%Hk$>!t41y!31-8QH7Q!t#,f0QH:O3!sh+!30X'!ty+1FO2SH!6MJ$QER!t`+!t4+!sG%!1fd$QEWO3!/0I%!s>%>!/F'+!,X$$!-4}$H<O2!/0;%!sN%!1ir,SH@!/0;%!sA%A!-5%/H?O2Q3:QH!1%z&!s['B!/00%!s[%C!-4~/H!#eC%H?Q!'4i/HD!//}%!s[%E!-4S+H!6{f$!sN'F!//}%!sN%G!sN-?!//}-HHQH<!s=&!&f2O!%\oKf5!'1F$HIQ2aQ!7>H&!5h~%HJf=!'31$HKQ!5id,!'3-%HL!0>'%!#QI'!s%0!+</1eQ:?O!1EN6!&_`+!+;|'bQ6kO!&_S0!sv6!&a&16c!6nv>!t4+!'2n+^!t47!#DC$O3O3SHM!#DJ+!'1E36o!6lq-f2Q4e!'1u,=0f7Q6mO4O4SHN!#`2C!s=9!-$`_7y!2{L3HO!#X2B!6eN~!ty%!6ho,>h!-+%1HP!tLD!&c/[!2o:'!tnB}Q!1CD/HQO7SHR!v4~Q1sQBg!x/-~!'5\$HS!#N:+!w|C4!wCJ9!$Ij/!&di%QO2O3SH!#]80O!%qeiQ!~y8!-d367O2SHU!,B,-SH!7K-,!$+N'!#4&&W!%q&+E!,Ue&1Ff4!',[$!sj,XQ2aQEFQ!6_{$FO2SHYO2SHZ!sf,!-cl'1Ff5!,|:%H[!si'Q=V!#:A'f6!#<T%\Q1Xf7!v[&!#_R7!#_dH!%rD5f0f5f;fB!,440<fCf:f2fAf1fHp+03SO=SH!%fT$!%gz~!%gzX5`!#=`+^!#=H,!/z@,H=!#=H%!sN'!2hS,SH`Q5g!sA,a!#=H0!2hY%H!2hY0SHbQ5k!s[,c!#=H0!2h_%H!2h_0SHdQ5o!s[,e!#<x,=!#=H/fQ5r!sN,!1d=,H_Q:!/zX'SHhQH=!s=&!#=HxQHIQHJQHKQ!#<n@!#:\,!#9xD!#8if!#7eD!#6G~!#gH,7|QF~O3SHiQ4jQ!#6G~!#6G/V!#6G$j!#6G~!#6G1HVQHWQHXQ!#4}-1XQBLQ:xO2Q!#4t6!#4j'V!#4jtQ!#4@~!#4@^O4QH9Q5]Q:yO1!/y3$:\O1SHk!s;$\!2\`0HkQH8O3SHlQH;O2g02b1fc!#SM3!$\Z$!#Sv14len!wk/qQ!/B^/`!6jO,4d!'P4341!%EB&Hm!$`n_F!/$f$!#A+'!}-C!|d@i!'H^/SHn!sua!0rh$!0{G'Ho!suCD!0_O,!#D08Ho!#DJW!vD%!/_S'QHn!%M/+!}lO!x^,2bQF>Q8!8D9%1sf!-%_%3:!31,%Q4z!#:4%2O!%Eg%Q2bQ=jQ<]O2Q7!&z:B!}@2!-bC&!7gA%p+030p+034p+038p+03H!%M-&Q!6OR$37O2Q!7nC'!6O9'!7n;$!5hm&Hp!#=4$!s6+q!#33+Q!6OA$!sn%;!#=-,q!#=-%q!#PN%!sU'k!sU,!7md,!sU$2bQHqQ!';C2!sU+!,5~&HpQ!';C0!sH5qQ!6Nn+QHp!s:&!#<GU6VQ6X!%^x5!~-86c!1,P+SHr!#Q[3a!#Q[,!+g\:!2Vb'!3RJ+c!'4+'!#R^;<xQDE!/Q91!s/&!#Rx'i!,nq%!,ns'!#R=-O!7gR=6!7@o-6mf3Q<~O4SHsO4!#R&~1!$nV0!#R&+}O3!41-0!#4/C!#P7[!76FO!,&P'!#6`E!v6a:S!v67xO3Q4i!+i^Nx!vXw!76{$!%pU+!xPDAQ!76m-Ht!#9F_!%W/$!,%#+Hu!#:=`@Q!%Y4-SHv!vQ[GQ71!y//!zRY5F!&;T+!sjY;!yW&7{O3SHw!#;9>!#F/l!s+$9!#6F;!45S0HU!+e'/!,q-,!#9@$!sU+QBkQ!+e&,!si%!8&<%Hx!#:&%!'[}$2!-xs&b!-1h$7!'7}+2bf8!+eT$Bn!#:^&if9!2P]&!#=4%Q8<!#=5'1XQ8<!/|s$<]!#=r'9!tG&y!#=JA!#G|a!s+$!8Yc$f4f;!/&/&!-NU,:!#V%-9f1f!$-,,p+03Xp+03\p+03`O!'1B$!#Hp4!#H@q!xh4!#<#1b!8X-+!#GK6!s/%]!8Wx-!sM&Hr!#:d9!%etD!#F7D!#49D!#3dD!#37D!$>I-!#FNo!16v$!~;=!~5X!}{4CI!|w,4!1AW$Hzf1O2SH{!,5R$!-@l$!|}'!8P~'5!-\Z$!4@W+2if6!#`?$!#G:+5!sD+4}!|{%!8PcC!|\C!|J%!$7H338!$si6!|I$H!|N,O!|9%:!%5I$p,3GloQ!,Z_$!6$s$2KO2SH|p!2Jg,Q7E!-=++!s%'!$EH,!%uja!#K}$!/`P+!#=iu!1K+%!%<t'H}!/3UG!$G,-!u8E!6B',O!%ltnF>f2!y\+Hzf2!7uI$Q7AQ2bQE{QC;!$F`M!yZ,!$=|@!#N=$2h!y[+!$zF'O3!&Pq5!x}no!x}g@!xPU!$T28!&/OB!t}&!&:Ng!$LI9!%JJ&f1!&:&'Q2aQH{!xu'3Nf8!#S}$!&9vW!$Lc,bQ53!~Y&!y55!%QM$!$?w/!y5/!&-[%g02cC!zi$|!sS-!#3R$53Q7E!$&P$!$HEZH!4T71!$H+C!#50$ANQ2K!$Wl$!v&%!,g5,p,3GaS!&Y7;!$SbO!-X`D!-XAf!-Wz~!&]F-!wQH!-Wd~!-Wd;C7QC8QC9Q!-W53C;O!$]0&C;!#Fc$!-Vxx!#[n$!{6$!{T%!-VxR2Pp!$Mb1!-Vx'{!#<y&e!4L$/!$rU$8t!|Z$A!t?+!uq'5!$1?%5A!ui-!/Qj&a!/Qj%2PO!%#S,2OQ3DO2SH~Q2bQD`!sz43!'r4%D`!sz,!|8~!|8~!|8w!#46+AB!{f~!{fI=k!{^%!#F+%!{]~O!#8$/SI!#90%!{hUQp+03Ap+03Mp+03Q!{h'i4S3GakpB214SQB{!s]-!uR$eQ<J!,mW%cp!,nH'I1Q2a!$Pt%c!%x%3!&}S%cO2O2SI!,ne,c!,ne'I3Q2aQI1QI!sJ$4!sJ0!,ne%I5!sJ$3QI4O2SI!,ne,c!,ne'I7!sJ$5QI6O2SI!,ne,c!,ne'I9!sJ$7QI8O2SI!,ne&c!+dN$I9QI:O2SI!,ne&c!,ne'cO1QI;O2f@!#e'&!#PI%=!'-$%2A!$]v$37p+01EfK!$@I%H!$l]&EIQ!1Y|6!-na%O1SI<!1Y|F!-pU&I=!s~03:f1QH8!#7+'H8f2!1Y|@EIfC!$j/$SI>!$wp7!su0QI=O2SI?!$wpB!s['I?!$wpB!sP-!$wpA!sP-!$wpA!sP-!$wpA!sP-!$wp3GLQ!$vx,!sP-!$vx&GNQG!2oG,N!$vb-N!{Q%@!sB,!$ve+!sB&A!sB&O!t&/OO!$w|-P!sy/P!s]%!%S{&Q!sy/Q!sB%C!#4T&!$wD~!$wD1!$7W'SID!#avF!$$v+TO2!$w>S!t2IHT!%_R+!$w>fE!v~$!}j&1!u0$f!%R55EQO2SIE!|>+IE!%vb$!$wE<7KfS!%R&+i4T3_H!t\$4Tp!$w7/!$vC>4P!$w]~!$w]~!$w]n!sR$!%-W&I<Q<!537%!'6r~!'6rWD<Q!,zhY3lO<SI!#dF$!$<Z~!$<ZXBbeQH>QH@QHAQHBQHCQHDQHEQHFQHGQ!$PQ1!';P~!';P~!';P~!';P~!';PV!$J,$!0o[~!0o[~!0o[jE!0,Z$!1Hi~!1Hi~!1HiZ44OISI!~e%!#3s:!';K~!';Kv!$^e$!1Hl~!1HlYBz!t|-!#7u~!#7uL6;eSIHQ5`!#K3&!$MU+3!3OB+QI!$MU%!#KX'I!$7G0!sc+!$MO,I!3jv%I!3jv0Q5k!sU,!$MI,I!3jm%II!$7G3!sU+!$Ls&I=!$7G1!sH5IQ!,]M+Q!#MW$IIQ1!1Ho~!1Ho~!1Ho~!1Ho~!1Ho0!8NA$!1Ho~!1Ho~!1HoP37!1Ho~!1Ho~!1Ho:44!1Ho~!1Ho~!1Ho9!#3q$3eSIJO6O6QHkQ<JQHlQH;f0O3O6O8!#[:1y!#[:%D!#[:+:!xm&!#[::y!#[:'K!#[:C!#[/7:!#Z8+:!#[/DQ!#[#:!sm/!#[#%L!#[#C!s[&IL!#[#C!sP,!#[#B!sP,!#[#B!sP,!#[#B!sP,!#[#B!sP,!#[#3I@Q!#ZM-!sP,!#ZM&IBQ!#Ys~!#Ys<!$['&SIM!#YsPX!#YsV!t2HHj!#YsqV!#Ys0X!#Ys9VO2SIN!#Ys+N!#YsG!9OM'pB!'&q'T!#Yl~!#Yl~!#Yl~!#YlFKQ<!5em%!'\R~!'\R~!'\R~!'\R5!%Si,:SQF~!$MX,!#A$_!'\Zc!/sL$8[Q:xO!#tv4!#@'B!#?};Q!#]T~!#]T_!uj%:yO2eQH^QH`QHaQHbQHcQHdQHeQHfQHgQ!$pe1!#]\~!#]\~!#]\~!#]\~!#]\V!$q4$!#]\~!#]\~!#]\m:x!1N9~!1N9g!#\^~!#\^~!#\^:!4P,%QIHQ!#Jh&9Q>y!#Jh1!/-}&p,1S!/-s-3!#G,$!/w:$1O!+#b$Z!s,%b!9oC%S!#=8$!s$'!z#$!/&u,!$'%'3e!t5&!8UZ'H|!t+52Nf!//uq!8T[I;!t>$XQ7{!#;I+!#Ef+!//:]!8T<'XQ8[!1NC$2!//$Z3BO5SI!yq%:!w6:!$8L%!w5+2!:]F/!xK-53!wE~!wE+!wB@!8_,%!$h7N!wo&I!-dB-!woi2bf2f!/3w,!:7d%!wtBQ!wUC!$4+03ef8p,3Gblp,4GL15OLi4U2E!~u$4UQ<cQ1pg02c]!&]w'!$|F0O4SIPfbfb!%]^%!+4|+f!+;V-SIQ!s?,d!+3Y9SIRQ!$5K'b!'#03SISQ!$~H&g02dmSIT!'-#-QFCO3SIU!sK$!va$!%Ft&!'%;%!#eF'!'-_-f1O3SIV!#eW%V!'#~/!:\#$SIWO1O!#MM14RSIX!t|/!&wb2SIY!t|+Q!tw&!'#{$QFMO3SIZ!tv6M!tv83tbl!tu%!0Z:%I[!/-C%!$e[$!tf3\!tf/!%c#-GcO7SI]!tf2QGaO2Q2{O3SI^!tc&6T!tT2QGa!tQ%!%7J%I_Q1EQIWO1SI`!tQ5!/ID$;!tQ%!&qE+SIb!s?-!&`a3SIcQ22Q2!:i\-fbg02f?p,1SQ7EO2SIdO4SIeO2SIfO2SIgO2SIhO2SIiO2SIjO2SIkO2SIlO2SImO2SInO2SIoO2SIpO2g02gOQIPfbO2Q<cQIRQIpQ1=QIQf0!|>0<cQISQIof6!s1$UQInp,3Glw!s5$XQIm!|I$!s5%YQIlf5!s1$ZQIk!sO$t!s5$\QIj!sO$!s5%]QIif!t'%^QIhg02h[!%iQ3!sE$aQIg!wS&56QGXQ!%sW%!w_'G!x}&G[Q!wJ'!%sA4!yt,!sJ,!2#1F!#6=8!-j2H!#YI$!t>$!#5h'!#5[9Q2aQ!-j/'!tp%!2#A'G_Q!%lo&QGaQGbO!$2%$Q!s+$R!vB$bQIff4!s1$cQIef3g02j:SIq!y\3Q2>!&g/%1qQ1r!s%$sQE!y@$rQ1sO2SIsQ1uQ!s4$!-K:%EkQ8]Q2HO4Q7EO4Q1yQIsO1SItO3f2Q!t46!sU$Q7EQItf1g02kC!sI3O3O9O9QIee!%`w4!%a#,lKfb!#6r9QI`fbQGa!#4p%!#3#$QFV!|V&QIdO=ef?g02m]SIu!#el%@fbQ29Q!;'i&Q<!$nl&Iu!&jP%k!sM$!sK<!&j\$m!sP$!sK8p+03^p+03YQIsg02o?SIvQIsf0!sR+O3SIwg02oVp,1Rf1f0O3Q1r!w;%p-0f1!w_+!s4%!{S%8_f1O2SIx!#^4'5Pf0!$Z%$!45E$Iyi4V1pn200114V00012014N14Hi4W1e!s?&W!s?'V12>SIz!tJ+QIwQ!s5-p-0f2!tY8<3Q1XQ29!t_%{!#_E+{!tb+!wn&!te$|!t`01!t`%!t[01!t[%i4X2HrpB114Xi4Y2He!s2$Yf2!t`$!tX&!tx$vQ!zh-!vb$4!w#-!u+02QIy!v27!sK03Q!tu9!t[%!tU%pB1!:+5%!tU9!|?+f2f1O4!tb3!x5+!/Zk'f3Q5Pf2!x2-Q<c!w#04O2SI}O2SI~!w&'}!'c]'!w&'SJ!#Od-!#h8T!#DTVc!#DT1I!&zWK!/%w$!'#8&<2O2O3SJ1!#^3+4N!'\2$J!#68'!#DmL!8lw0Ixf!#gL&vf1!t:$Q1XQ8Pf2O2SJ3!#g&6!s+$9!$dk$1Xf5Q5Pf4!wh+f!$dt%f1!'_H8!wC2!%@vE!$if9!0|IA!'cv%M!#km5!#kSDJ2Q4=!#kS2!$X2T!uo/!0zg%QF!$vX&!zl&J3f3!#k6$!#VC?!w6&8_f5O2!w8&!w1-!tX%:!+Ve$I~QJ0!&;F%4X!s+$Y!s+$!'\L,4!&>s+!~0%1!~0$2>14!'o{$V!sF84V12>!s@%pB2!t+1WSJ4Q!'Zx'!'Zo0p+01!$RP%O3SJ5O!'Y:/!vG,!8lt~!8ltCJ1!#gmV!xU-!8ln-!6'n$!$\}6!|W6!-LI63Kp+03O!xI'SJ6!|N7!&1jD!5~\J!%7?$!&1jKQ1sQ<\!$~n$!&1O2!1%1,3G!y@%2:SJ7O=p+01PQ!y>%!'`E$!'`<0p+01B!y>,8!y>1QJ6QJ7O=fJ!si&!'`=$!'`40f!sf-9!sf9g0317SJ:p,2LB!#A/,!s8'!#@w-p+03S!u,$p+01Lg032WSJ;Q1tQ1tg0338SJ<!+]^%2CI!sg%50g034ZSJ!$#f%f0O3g0357SJ>!s8,!#F#%VSJ?Q:lQ:rg035TSJ@!su41Q1F!#:_vv!9#e$J!3,~,v!#9B[!#8]$!3DA$Q8q!9#9%JB!#Bl'4rO2SJC!9#CB5!-\J-!|#-+02OO4SJDp!#9M&!tM'!&Da~1sQ8m!&P>+p!#8\N!&D^<8q!$;f$!1%~0!v%&!&:q@!uz$!-uU%O7Q!z;7Q!z6'Q:lO3Q!z2'!s4$O6eQ!z}%J?Q:mQ:qQ!z/58^!z/b!yh/!w#@tQ4AQG!8G|`!yy%JCQ8d!yo=Q!yN~!yN4!&J{$!yChGW!y;@Q!xyMm!xy0m!xy3nQ:p!xy67EQ1h!xy~!xy2:!xyk[!xy~!xyO!$$5'!']M%h!$2`'!#3Qi:U!s{$!y<kn!y<0n!y<3oQ1z!2;w&OQ7EO1!w=$!sz6f0Q1S!#;%$2>g036iSJF!yt7S!yt~!yt,B!ytkf1!ysI!+tN~!+tN~!+tN&QEKQ!+lRv43OISJ!#zP~!#zP~!#zP2EN!2IX~!2IX'!8Y?$!#39g:V!#31I8Q7GQ5]!~C$O6!#3>Bo!#3>/oO3O6eg038E!#3@$O2SJHO6!s$&8fJfB!#3\+DX!/1:2!/5%$4SJI!s@35OQCdO1SJJ!$IG%!0,w%O1SJKO4SJL!8LH$JMO3!#:m5!0u0&Q!#:m~!#:m+!-|}a!#:m'!-|}>!#:m~!#:m3!0=1%!zGgC_!#:RiDX!z:/DX!#:R1JIQJM!xy6!/5w$!xy,!#V|/!%w6,!s1&g!8|B0!#N1YH}!0AL1!sd:!yq@qQ!3qG/JN!zQO!/6v,!#]icQ2bQA5f1!0Av+4S!#f;,!9`_$Q!00E5!{%1!#]y+!%Gj'!#Oh93?p+03K!&eZ%:Q2bQ5!0/m$!#7,~!#7,'D!{dmD!{dJ!|8$e!/D@$!{pDJI!{p/JI!{p3LQ1z!%4=+A!4jl$SJOQ!#CJ9QJJ!&ig$012>Q!#CE4CdQJO!#CE~!#CE0!/>qa!#CE&!/>p>!#CE+2!;o6-!/>]$5`QA!6N{%JP!2o],!6QH,5U!sI,QO!2VK$!s6'R!&:A,JSQ5g!sA,T!$kp/JR!#}I$JR!$kp/SJUQ5k!s[,V!$kv/J!%3z%JR!&:A0JWQ5o!s[,X!$kZ+JQ!&:A-JYQ5r!sN,Z!sN-RQA!6QS+J[QJQ!s=&!$HZ~!$HZ~!$HZ~!$HZ~!$HZY!4+p%|!9tX%!,;m~!,;mwJ\!x?`!,;m6QEL!#bn%]!,;n~!,;neJ^QJ!$Hn~!$Hn~!$Hn8!#4P$3SJ_e!s8&2zQC!'5'$!$lo%J`!xE-!#Z:~!/M{$!/'4+!#<&$EQ3QO1SJaO2SJbO3!#ZPpD^!#8{%Ja!#xW$!#>FJ!0SU$!sb&O!sb+eO8QJKQ<e!#FQ$!$a;~!$a;~!$a;~!$a;:!0PO/!#5N]!$a0f!#?}/!#3xH!%Vx>!%@7Uk!3aw~!3aweAPO2e!vL'dO2eQJ`!0+c~!0+cx!zTB5F!3A&E!$@X$!#:_$c!+TA'Jd!vS-!x#~!x#NJce!t{&AX!#Gi%4r!%2:%!#Gf&4r!#Gf/!sF&SJ!5xV$!s6,f!%4R0!sn+!#G`-f!#G`%f!#G`/Q5k!sU,!#GZ-f!#GZ%f!%4R3!sU+!#G+'e!%4R1!sH5fQ4!2v@+Je!s:&!%4R~!%4R~!%4R~!%4R~!%4R14s!%4R~!%4R~!%4RT4r!%4R~!%4R~!%4R;3!%4R~!%4R~!%4R9!#3q$3!#Fx,!#Y}%!s=%O6!#k1CJL!#['/L!#['%!#j|%g038f!#jv&YO3eO8g039GSJgg03:TSJh!6:,&@fbQJgQ!s7+!$NY&!s:0!$NH$g03;nSJiQ1{!sB3`Q1!7Ew$3=<SJjf1Q<JQ;cQ;hQ>y!+rG1!%6i$1f0O2SJ!&|'&!$au/O6QJiQ2ZQJh!tL,!$OT$!$>Y$!t0-<=!t0&!+ra-J5!s}9!t#%:s!t#&!$7C'1!76W$B!t#0D!t#'!+ro,J8!t#?DY!t#%2@fbfJQ!$9R$!sy-EZ!sy&!+rw-J9!sy;g03>YSJlg03@3SJm!xt$!w~0lQ!s<1!x'+!s?4!x0+APSJn!sD'!+Oo,!x5,!$Zf,!0C}%JoQ!7h:$1O2Q1|Q;]QJmf2!#p~$pg03BjSJq!zm'LBf3p,3Glb!#4]2!,>79!/3,&!'%614g!:pc/JrO!2yW[!&L`V!#X}$xQ7v!#O_%!$ND'A2O7g00gY!se7O5!#lGa!'&h$5!4o,&!sr`!#m;%x!sr3FgO!&;tm!&%M'1v!,T<$f1!&MN%7;!&LV'3Q3C!+Kk$;!&6@$2b!,II%Js!#:@Q9f0Q3:!5:R%!;[{%!%{y&1wf4!&LC,2p+02Tp+03O!&<7'!'W]$P!||,3Q!}&&7g03DE!|I+!#4%/X!xG$!|I-!$Cf1!#3I$!|8%:s!|8$Jp!v9,51f3!$po$3Q!:?h$!#FM$tO!%;T%!$W]%^!sM0!9Hl$2SJu!sM17E!sM0!9Hy$2SJv!sM2G!sM,!;,r$!wX$!s/$1|g03E^SJw!}i%4O2O1!$\i'51!x-$!w+$!tr&!~?05!~?+!~BT!s614!72h%f1QJrO4SJx!#vRY8J!2Qb^!|T@!&FF$!:X1'!2Y30!t6:!#w5,!|{%SJy!|~\B!#\20!s%+!#vz%9!|~+!s7%4xf4!&M9&!|}$4O2Q!|t1SJz!|wG!s+$Cf0Q35Q3:f6!xz$!$Dy-!$V9$6!}$-1p+03Ep+03Q!,G_'!'a;$?f0O1!{Q0!yy,!{F5!sB,!{;5!sB+!{;3!t'/!+9&'!t'6!sB,!t'5!sB+!t'0Q1|Q!|9'6!2Rg%!t9+!'2w'!t9&!|907!|9G!{]]b!{]1!y||GU!y|+!yRX8!v;$!yR58!yR3Gp+03S!yRA7E!w:-!x15!sB+!x11!se/7!sI%7!se7!sB+!se-!xn/8!xn07Ef8!sW%8!ss'!xn09!xn~8Q8Y!xn~!xn/Bk!xna:!v;$!xn5:!xn3Ip+03U!xnBG!w:,!wk/!sG/!+@v'!sG+!x2/:!x21G!+?_+!sU%g03G2SJ{f;Q7E!#FL3!$$q|!$ka$B!'se$J|!$L<k!+g@$FO2SJ}!$EQ?!$Y2@[!03J'!$Eo~!$Eo~!$Eo~p+04?!-3C~!-3C~!-3C3ENe!xTN!/=vv!3~QL!/=LM!/>HK!/lC~!/lC~!/lCk2[!/Ei0p+02!'^-&!/l@&2\!/T#&2z!s5/!#kj,!s=,!/l:42]!/FW$J!:Y{%J~!/F32!sK,!/l442^!sd%K!,ne%K0Q!0554!sK&!/l-12_!s<%2!0551!s>'!/l$02!3i1$!s0$!sV,U!s@,!sP,a!s6+!#4|v!/A0~!/A0Ip+01nQ6\!&M0$!/k%,!#pz%+03D!03734!8kv+Bu!s6/3O2QAwfzfe!#=U$!#V'$zfeO3SK1Q1|QK1O1O2SK2eQK2QAwp+01_ff!sU-!s8'3SK3!sX$!<Mv$K4eQK4!sX&`f|!sX2`f|O3SK5!sX$5!sX%6eQK6!sX&op+01h!s[2!s;&3SK7!s^$7!s^%8eQK8!#kf9!&zR1!/Cd,!s8&!2ld&4]O!/CX&!<ax+vQ6h!&P{,!20a1K9!#Ss8!#T#55!-&}$!:IS9!/lb1:D!sO05!;/A%SK:!#E}Y!$&dE!5~d%gO2SK;!#Sq-SK<!#r|~!#`z'@6!'-\$K=!'^H/K;O3SK>!#s@4!#HwQ!u{C!;B=0!;G0P!tA9!;wmB@!,f|$!#co$}!%O}9!#cIW}!$5@/!sr,!v9e!2<|/<O1O3Q78!u--O8O8SK?!#wzc!#L}<!#M$'!'Gb$f5O2SK@!'a@82!3G<%K!/Xb+!sb%!&#2$[O2SKBf3O2SKCQ!#`\&K!;BQ,!74{$bf6!-TC%!'3D,6!'3D$!sv+!8<Q$!'c',X!2M/,<O1!2BC'!$3#0SKD!#eO1!$3<Of0Q34!#8Q$2!:B4$!s0&!#ON1p+02Bp+021f6p+02!s'$7p+05Pp+05X!&ba+Z3H8!%26$Zi4[3H81!s3$[i4\3H8!,0V$\i4]3H7!08m$]pB!/De~!/De~!/De~!/De~!/De~!/De~!/De~!/De~!/DeF!$YX%!#Xx$7;!#X>1<!#X>$n!,:8&!%~h%!,:N$1!,:N1!sF41!sF11!sF20!sFB!sf;!#q;8!#pu0!%5o'!#|?$!#po$DY!#po&!-kN$3!#W5~!#W5~!#W5~Pp+047!#W5~!#W5~!#W56!#<|2!+Y6~!+Y6B!-aJ$!$isU!#?>7!+XV-4rQBk!$I<3!#=+<!#<x+!+OkFCp+03O!#k&$!#{X%f1O5!5Mj+!$vF4APQ4rO4!s=31XQJQ!#@S%EQJa!5Mz,!#ym$!#ec&:\!#qh+C!&7e'!sB%AP!sB,1X!t9&2SKF!sM1KE!sM0!t>%2SKGO!#qY85!#f]/:\!#r4+!tO&!#ki/6!#ki~QCa!#ki~!#ki-l!#ki`7!v;$!#ki47!#ki2Fp+03R!#ki@AP!w:,!x<6!sB,!x10!se/!#FH'!se6!sB,!se,!xn/7!xn0AP!#r2+!ss&!xn08!xn~8QCg!xn~!xn/Cj!xna9!v;$!xn59!xn3Hp+03T!xnAK!#vb,!wk/!sG/!#qz'!sG+!x2/9!x20KE!#r0+!sU&J{f:QAP!#qT~!#qT0!#qF$!$sGfQJ}!13:B!#q<=Z!#q<'JPQJSQJTQJUQJVQJWQJXQJYQJZQ!$pq~!$pqjQJ\QJ^!#A,u>!#A,~!#A,~!#A,3J_e!xTN!#q<~!#q<D!#HSL!#qf~!#qf~!#qf~!#qfda!#qf4b!#qf2b!#qf0b!#qf8b!#qf:c!#q$%HO2Q3:QKH!#qf6c!#qf:d!sd&!&lD%KI!#qf6d!#qf7e!#qf9e!#qf7f!#qf'f!#qf1f!#qf1g!#qf~!#qf~!#qfEDjQDl!#qf$!0~^&!#qf,!0~Q'26!#r,'!xY$p+02!&74$!s0$!#r7,K!#r74S!#r71S!#r70{!#q`/!s5$3SKJQ1|QKJ!#pK$KeQKK!#q'%gfgO!#q$0gfgO3SKL!sX$!=mp$KMeQKM!sX&hf}!sX2hf}O3SKN!sX$N!sX%OeQKO!sX%20p+01[!s[1!s;'3SKP!s^$P!s^%QeQKQ!#g'8!#q2,!#o}D!#o%~!#o%,K=!%&|'!#np~!#np7Jb!#mU6!#kQ~!uh$!#k@,J]Q!#k/0!#js0!${o$O2Q!#ihl8!#ih'8!#ih7Ip+029!#ih$>p+02?p+05Wp+05_!#ih+^3H8!#eK$^i4_3H8!#e^$_i4`3H8!#eq$`i4a3H8!#f+$!7B4$!#ih~!#ih+\i4b3r!<\6$4bi4c3q!s3&ci4d3H8!#gm$d!s+$Z!s+$[!s_%!s+$]!s+$!#jU~!#jU~!#jU~!#jU~!#jU~!#jU~!#jU~!#jUW;!#jU~!sF92!#j/&!#j;:!3N+$D!&PK$N!#T@$Y!s,%a!&Uh-!se,!-[#$!%4q>!#86>ALQ4j!8tn+!#7p@!t7$B!s]$OQAMO3!#6W$!,4m2APQ<!5CN+A!5CN,d!5CN/fG!5AU$!,4]&!sJ%bQ<!#bq%3NQ4XQ4Y!sc'Q3D!2a?%3DO2O4p+02RQ4X!'ef+!92N02RO6Q<MQ!92723DQ2{!1Nt@!#ds&5!uO'!w$]!0k,$5D!w$L2bQ5IQ5IO2!v}%!&$z&!2j`+!%+nd!,7=D5{!%+c'KR!uv_!#?&$5DQ6qO3SKS!v+$H!v+O1XQ5I!,;|$KT!s4&!0Fa'!v?7!4-\23KO!&+Q%!4-\&!9'L/!x~$!9'L'5\!tE$!+z?+7D!9&~1!sV%2O1SKUQ1eO3SKVO!+yG37D!s`%KV!4%a%7DO!9&y-{!$N0$K!-@o$!t:&1eO!&+~$!9&y'eO2QKUQ<e!zu&!%<i~!%<i^Q!#CB/!+J%04bQ!9Tg0<{Q;q!+u&5!$:O1!%^[-f!%^[Q!#H@9!0~H^7yO!4e]h!s=:70!#gr$!$;mV7!-|'0!sj;;!=b2<m!2F<,!uN+!<#SQ!#iG6B01!4;A71!0x-2!34T$4!;YM5aQ4U!+6u,;!$yb$!-v#$aQ4y!'3q$!ya$!<$^A!#j@5!s+$D!#hY$36QDAO!<}T%fCfB!#8i2!+oA$o!;Y8A!#b/~!#b/@H~e!7T[N!%YP~!%YP~!%YPF!$F1-Ew!9#z'<~f9!#3O-!4z'49!4zW&7!,%U$K!%OtC!%9zD!=<7D!%:D~:!uP$}Q!8Tpg!3CLp75Q!3C'9SKYO!%[u~!%[u^KZ!zd`=P!3C#1=Of!,#>-K[!%\:/7?Q!8o?>!269%!264%!8mB:K\!#Xf7!#XlH!%\fxK]!%=V=!#r{,D!#r{4!=5a%fJf;!=5Y'!$4}~!$4}~!$4}5!#ED%!%J-$SK!8m0~!8m0YKR!u#-!#;B~!#;BL5{!8m0$!#H#$!8m0,{!$N2'QKWO2Q2z!#HL+!8m02{!%OX4K!&s1%K!8m05{!%OX4K!,'O%K!8m05{!%O61KW!%OX1!sH5_Q2{!sH+!#JK$K!8m0~!8m0~!8m0;!%OX~!%OXv!=TF$!%OX~!%OX~!%OXP2{!%OX~!%OX~!%OX;7!%OX~!%OX~!%OX9K!8bL1SQ5^!,+]-5SQ7DO3SK`QKVO2!']8+Efg!#VU%!6lm&40!s>$!s<,2Zp+042!sA$!s<,!%IQ'42!s;%!#c%$!,Y]$sQ7D!yb&!8a_$!']y,KU!8aX'K!/?7/!{I$!,T@'e!sf0!:0''7D!']e+SKb!sf6!sZ$p!=FY%0O2!8b@%=uQ!8a:,7!+G#%!sx$!4[m$Kc!-cA%Kd!']s$!8`4$>4Q!8_A,!s^'Kc!-cA%Kef0Q>:Q!8^N$>?Q!8]},!sS-!-cA$Kff0Q>DQ>G!#NaM!$/rL!$#tR!,<N,!~i<!s%&!,QO:!13\,!7qz=<!$oEF`O3Q!8XG+!#[aD!s+%7m!+~J+!+~:]!1~0K!7o~7k!#[\i74QHQ!$j{E!#:Y`!u:6zQ6v!<:_~!<:_0!%P?+76!ud~!ud%!$n~%!=:e%K!,Q=,>h!4WuQ!%UT8!6j}H6vQ78!'e,=!tA:!6lKmo!'eO5SKh!#Sh&!#Sls!$'^?!s%+!#Rd'5!15K-2af9QHYO!8O[28A!1Ye1Q6Wf<O!8OJ38A!4Pa/!#77$5QH!4qP&rf!-ZB$=V!#8$'BrO2SKi!#8c%Br!/Jg$!,83,!s+J!#SOT!$,O,:fB!#It$8>!,S$$!#RC%<f4fCfW!,R}+fI!#bd$A!wg$!#bd~!#bdWpB!'jP&!'hB~!'hBAKUQ>yQK`QKVf0O3SKjO6Q5SQ<J!s;/k!8Jb%3^!#@H3lQ!#@/GlQ!#?n;lp!/XE$f!-|12!#?J&!-{e-Kef!-{L3Kff!-{3;!#?E,!-{3$Klf!-{3;!sS-C!sS%mf!-{3&!#?rL!$GjL!7']~!7']~!7']5!#MCA!s%3!#Aa1!8pl'a!#AC+!#Aa=!8qM'!#B9+b!#Aa26c!#Aa6SKnO2!tM=d!s~34^!tV+O3Q!sc%!#BI&O3SKo!%2Z8!%_O'DG!#jY3<~f4Q7n!5eY-pf6Q7r!'CR$SKp!#B}~1!2B/0B5!83d1Kq!#@aY=;Q@@O7SKr!#Bx~1!2D>7z!#yj$=2O3SKs!uC-t!uC[<!8'P$Ku!uC~Q1!6k<&!$D-%!4q7$SKv!#E5b>g!4w0_!u2J!2Fd->h!9n4$Kw!#DXf!%sHl8!#~-1=>O!4P}G7y!#E`4SKx!%7<d!#Ju$!%u-&!>h--!s}'!#ED+SKy!#EMy!5XhH!#7yO!#Ez,!=TZ+SKzQ2af<Q8;O2SK{!#F$1>s!=Sa-SK|!#qb$8?O2SK}!0d;/8!&b`$!9bb$=O2SK~!#F`-BK!8o+0!8,A-8!73$%!#Fg,Ki!$jb%8Cf!+af%>w!$%U&!tp&;Q1vf<!%8=$3Q8!96+&:Q1Xf;!$wY$L0O2SL1!#G5%L!3ie$!-u,$!#G%@SL2!#GJu!5U%G!#Gh$wQ1XfM!+td&3:fZ!#Gy$!%<A$S!s0+EO2SL3f8fEfSfZfFfT!#H;$!$g[-7f[fwf=f4fKf2fYf1f`fbfzp+04OOISL!$k-%!#Fy,!$N$?!74O~!74O~!74O~!74O~!74O{KUQ!#Jl&!#J_'1U!#J_2<B!#J_G<B!#J_;<Bp!4#o$f!/4@2!#J_&!/4@-!#J_&!/4@-!#J_&!/4@-!#JF&!/4@-Km!7O6'!7Nd~!7Nd~!7Nd~!7Nd,!#92P!#Gm,!#F|D!#ExD!#EYD!#DGD!#D$~!#>H$|Q4jQ!#Cr6!#>4~!#>4rKzQK{QK|Q!#=E-8<Q!#=4,!#;1~!#;1@Q!#9q~!#9q~!#9q~!#9q~!#9q~!#9q`fO!#9n2EI!#9nGEI!#9n;EIf!#9k&!+U--!#9k&!+Te-!#9k&!+TO-!#9k&!+T9-!#9k&!+S{-Km!+Se'!%#V~!%#Vn!#9k~!#9k~!#9k~!#9k~!#9kK!8[?$!#9k~!#9k~!#9k?1vf8!8U%$!#9r~!#9r~!#9r~!#9r~!#9ru!#8X>!#Le~!#LexB213!vN$!72r'e!$d;129Q!$l''!>~y$vQAN!,Pn$L!0~I&>!$kG&!%?x+!s[-AM!$la-3!+#Y$!:w-%ffQ1vQ29!72[$L6!%PY%!$h;b6q!%%`'!'zI%!s+%N!2[W$5!4ZL+!$oVJ1XQ2{!%Q4$L7!74Q$Q!74T$8O2SL!>0p$Q5!+{&&!$k|7!so$!sd+29!sZ%!vi%9!$p='L7!v[,iQ3D!?,v,!72X$h!$7+%4r!$o%AQp+03!3>w+KRQJd!$[c~!$[c~!$[c&QKZQ!$PEr9OISL!#5e$!$>O~!$>O~!$>O+K!7/&'!$nd%SL;!$L~1L;Q!&uc-!sF&SL!-h0%!s6+=!$M10!sn+!$M1,L!+K}%L=!$M13!sU+!$M1,L!69_%L=!$M13!sU+!$Lg&L<!$M11!sH5=QL;!#<@+<!s:&!$c^~!$c^~!$c^J!$bm~!$bm~!$bm1!#7P%}Q6q!'>0<!$a9~!$a9`!x<`=PQ!$`q11XQ7?!}f$!$`y-!$`B~!$`BXQ!#6#~!#6#~!#6#3!#3J'!&v&%!'=\V!+-7K!{R$KS!><6'!7-|KQ1!+-B%Q1XQ1XQ5J!y;%4!8=`6!%%$-M!%%$'!,wA_!#Ao'<Q!%Dh%S!#ApRvQL!#Ln&T!#ASB6QL;!#A@+6Q!#A@'j!%2W02QL;!7-m/L9!7-`,4e2PBpB214e!#rm-1O6i4f2PA!sA$fi4g2EspB014!1kb$4Y!#Fs%33!tG,fQ3DQ!#FhGf!#Fh12Q33f0!#Fh'eQ1vQ3!7L/$SL>!#Fhds!#F]28K!#F][4r!#El%8h!#FHK!sZ+33!#FH-?!x-+4r!v;,h!#FH0!zPd8K!zP+!%5pM!zP+8h!zP%5I!zPC>Q3!4y]+L>!uH,i!zP3!uW$!%:%&L?!s3,!zH5!']G%!z6%!0Ne=e!%:8;O!%:88!zV/v!#{W3O2SL@!#JSA!,zT%!#JS%!#:f,!%jVS!3lD,5E!%j+X8iQ5K!#;79!3kj<3@!+Hf5!u5T!$1K:!52&B!1Ag$!>J`&SLA!$0g-!s`@!'B7$!~/%B!-RT-SLB!v^Y!51i&1QL8O2SLC!#H|$!+CB$!1:|%SLD!w$?4!w$A!v}F!#;_D4B!um'iQ4BO!'R&%!2`;'!upG!ug'b!+=7$!uU$!%}b$5L!%=}&!uQ%!-b-'!{~/!uC&!%>63H!%>6?!||-L@!;Bd1!sB-!;Bl:<8!%>V1!sv12O1SLEQ5UQL!>~+%LFO3SLG!%>i4<8!ss%LG!;Bd&8O2Q<e!sx1!%>9~!%>9_!#GW8!'S||:EO!'SR~!'SRB=R!#I@Q!#I$;!,5L~!,5L`I0e!$+dM!#T^~!#T^~!#T^G!2$L~!2$L~!2$L2vQ!,5D~!,5D~!,5Dif5!,5;~!,5;~!,5;~!,5;|!9mV$3!2#=~!2#=f!#E;y!s@9!5|p=2!%NrU!s=96xQLAO7Q71!%B7&!#FB,!#EbQ!}tA!vh;!4n'-f4Q2af5Q2a!%Np$LC!$k`&!$LD%!#F?<!|\Af0Q!4mn+!5Xn&!#Fl6l!%Nm~!%Nm_!#IC$L@!'c>%!#DW'!:\i+!s:$!#l\&LF!#lQ%!sN'!:\c-LJQ5g!sA,!:\`0L!,ph%L!:\`1LLQ5k!s[,!:\]0L!&'P%L!:\]1LNQ5o!s[,!:\Z,L!>Q3/LPQ5r!sN,!:\W,LIQL@!sN,RQLF!s=&!#?4~!#?4|Q!#9~=!s%,!$h&C!;Ua,=!/&=+!sX+!:ZS4!/VX-!7U]&!5qw+LS!tB&!s/Y!tF+A|!4ke;^!4ke2!$hR+!s$/!$h[8!$hD&3Q7rO4f<Q7qO4f1Q>bO4!#BR~!#BR&!#pT~!#pTJ!#S>$=!'U_%!%TNf!7Eop75!sZ<!4io;!6V`=!4j1<!4mI<!7E_o!6WV?!;&@K!$:1~!$:1-!6Ui$!#Gk[!#4bd!7=#-5Q!7<n,!4gZ0BF!/%U2!$`4$!'VF+!&S_$!$;[-6f8!$df$@V!sc2!;&S1QHxQ!;&Y&HyQ!5sW%!6TP%!5s]'!7;x1Q3!5sE&:!1Qn$LT!5sl-!0Zu-!sM%<!5sl$LU!sM%Bp!&8R$2bQLT!?:$%QLU!0Zy2!s$7Q4~!#Jy=!#K,f!6Su3!#K?Z!&Ms:!&Mp/D!&MrA!$0c-B!$0e+4O!#Ke$!#ya~!#ya~!#ya3I!%H3'4Q5!-^m/1SLVQ5]!s90!%HN-LVQ<8O3SLWQLG!%HN-Bfd!#`r1!%HV&3m!sF$!sD5!,?d$o!sI$!sD5!'k9+!:<X/L@!,[c%!#cj%<!#eG&!%Hn3LE!%H-'L!2c'/pB!$Q<,LF!sf0<9!#{$%<!-[^,SLY!sf6!%Hn'F!$QX%!%Hn6<!-[a+<8QLFO2SLZ!%Hn%L[!%Hn<!s^'LZ!%Hn%L\!%Hn<!sS-!%Hn$L]!%Hn'!#^9LLHQLJQLKQLLQLMQLNQLOQLPQLQQ!#FU2!%Iju!%/z~!%/zl!s%/!#E00!:?R+!?fo'^!%0->!:??+!/JD,!#G11!#Gl'7k!%05/SL^!#F$/!tX1!:~D'!%LC-!?i'$SL_!%1c8!:}s'!7#{&A!tm+k!sS'!4&z,>!3Xq,SL`O!#G]8SLa!#GT7>a!53B+nf6Q@2!%tl/>d!%1++rf7Q@!,MX%!%1%~1!%Jl0B5Q6!/L1O!s=9!/xcKxQ4jQ!7mad=@Q@@!%N5~!%N5,!%1z,!t|Z@DQ=A!t|~!t|%!%M?/f!:9&0!u/[GQ=B!%OV~!%OV07xO3SLbQ!%6P44=O3SLc!6~Rg>gQ!@9?^!%8gO!%40d!vXABQ5FQ>!-8F'LdQKx!uQE!3_g-!vYP!t[@!'uk$!%V$'SLe!7$a$!t9B7!/#D,!%S7b=!%S76Lf!#Ob-!s$1!#Op~!#Op&!9@W~Q1!%5B/!6}1$!&#|-Lg!#Or+7!sF$P!0#p/LhQ!:<C-8Q!:<9,L!#bj+f?O2fDO2SLj!#Ov/:!3bZ$!9rv,LkQ!:;v1<f=!%6&'!:;h-Ll!9BJ-f?!9BB,SLm!%57'@_O2SLnQ@`!%5c'A!%|Q$L!AXg'vf@!/Sa$AO2SLpfNO2Q@bQ!9B|0f@!9B{0SLq!#OYI!s+M!#P'k!::6L5Q3:f!0`v$Q3:f!@0I$QL3f8f?fEfL!%6%%Mf>!#k-3f7fTf[fof=fDf4fK!7c_&f1f`fap+04<p+04@p+04D!6|?&!#M|,!$hQ~!$hQ~!$hQ~!$hQ$!%Y?~!%Y?FLEQ>yQLWQLGf0O3SLrO6QLVQ<J!s;/s!%Y?&[!#Pq3lQ!#PXGlQ!#P?;lp+01E!#P?%!%Y?-!#Os&!%Y?-L\!%Y?4L]!%Y?<!#On,!%Y?$Lt!%Y?<!sS-!%Y?$Lu!%Y?'!#PC~!#PCD!%Z;L!9^H~!9^Hy!#:gS!#M[,!:ct~!#Lr3@7!#Lr~!#Lr9!tI&:!%qxP!:b@~!v6-@!&sqc!$G\B4AQ=!;Dz'Lv!#M6~!#M60!:ahM!:`t~!t`$!#LY-Lc!#NpP!9d'~!ze-!:_odLd!%Y9Q=CQ>mO7Q!:_4$!tDC!#L:[LeQ=D!$02-!#JE~!#JElB!$F1E!#6eAgQ!#Il$LiQLjQ!#I#$!#H[$!#HE$Ln!%W6$fLQL1O2Q!:\+$Q!#H=$LpfOO2Q!#Gb~!#Gb~!#Gb+!sD$!'Fi%2bQ@gp+01@O2Q@hQ3:fT!#Gn$!:Z]5!:Z[7\!:Z]B4Lp+04Pp+04TO!ya%!#GqK!9e+~!9e+FSL!&zC$!%Dk~!%Dk~!%Dk~!%Dk~!#I@%!#I3&!#H~'1R!#H~2<B!#H~G<B!#H~;<BQJ!:%70!#Hv&!%WV-!#Hv&!%WV-!#Hv&!%WV-!#H]&!%WV-Lu!:#f+!#HD~!#HDC!%E;L!{^~!{^~!{^~!{^~!{^CfL!{[3EI!{[HEI!{[<EIf!+mN%!%MK/!{`'!%MK-!{`'!%MK-!{`'!%MK-!{`'!%MK-!{`$!%MK$!{`~!{`F!%NG~!%NG~!%NG_!#QP$fm!'FQ'!?Zc&!$G;%!#B&0!#{dT!s%%!#{j1}QL_O3SLx!#yz5@0!#yh&!;:n'g!#{E,!;vj'!#{>;!8sE'@0O3!#zw3i!;;bH~O1O2Q!#|N9!u-;!#{H;!$Cu9!;:z,!s+%!;:[$@O2!&qG-!7{D'!4~g7@4fA!+91/!;;+/!s}/AO2f:!sQ-!0ty,!#|E~!#|E5!&JG':HO3!#V\~!#V\?!0Gy'!+;P$9FO!?]Jj=!-RiA@6!0sx/!#}@~!#}@,!#y'16t!5%&2!udZ!#WsE!4|\,C!#{w~!#{w-x!9D9'!uo%=8Q@9!ud~!ud,!+nx+!#SI/!udy!$$f18I!uYeLvQB;!u/~!u/%!#Z}22!$&oe!/i$A=5!}-~!}-7!#3t,>h!$,JQ!#[viB<!zqBBQ5FQ@J!v2,!sUA!#3K$t!&Tk6!#\}~eQBj!#\}I!#]%~!#]%<i4h5__x1!%4u$hi4i!s5$!t:$4i!sb$!$gaZ!s%P!$$~0!'8O$A!<rt0!$%&1!1&j$A!1%{0!$Px$7W!&Vp-!8#f$V!$$5-Q2aQ@\fF!$R#1!03X%1XQ@!#s\$!$Re3B!8#>%!$%A/!?l5'!&7s$!$&4%!sc5C!;<x%!sc/>f?!sb%>pfE!s[1>xQ3:fD!$Sx2fA!uF&FO!&9#/!;~s&C!&61'NQ2afQ!s?+D!+IO'!$JB%E!+J%$!49o%Q=!AQ9&1vfB!$&X$CO2fTO2Q<!2OS&@Q@_!$IH'@_!v-$@O!&YRR!s+Y!#b%}4h!s+$i!sP$!$nkD!#b;$1XfV!v`$p+01!'p7$fc!$'9'\!s0+N!s0%!xr%GO2f:fAfGfNf\fcfjfHfOf]f@!#b^49fdfk!&Vw$?fFf6fMf5fTf3fbf2fif1fpfrp+04Tp+04Xp+04\O!#Vy$!#bbR!'\8$!'\\~!'\\~!'\\~!'\\YpB!%n0~!%n0~!%n09!#ZW3i4j2ECpB214ji4k3PC!%Fg$kp+03ROCi4l3CC!xs$4li4m5C112'!s5$mi4n4C88!s4%ni4o3CP!sP%oi4p3CN!s3%pi4q3CT!s3%qi4r3CW!s3%ri4s3C!%uU$4si4t2S!s2%ti4u2S!'f9$ui4v2S!+Uy$vi4w2S!x%$4wi4x2Q!u1%xi4y2Q!y'$4yi4z2K!ym$4z!#Pj$i4{3SA!t%%{i4|2Q!s2%|i4}3Bm!1d$$}i4~3G!BYq$4~!#`5Bi504BstkpB0150!wpCi513A!2J{$51!y_Ci525Bfill!sU$2!sUE33Bfr!sS$3!tWE42B2!sR$4!sRE53B!=3,$55!tTE63Ms!uX%6!zwG22!sL712!sL23!sL=i573HMopB2157i583HMp!s3$8!s9%!s2;i593MI!ys$59i5:3RT!s3%:i5;2RO!s2$;i5<3D!zA%5<i5=3HL!s3%=i5>3MW!s3%>i5?3MM!s3%?pB213ei5@4SH!sG&@i5A4H!88{%5!33?$bi5B3SZ!sG%Bi5C3SA!s3%Ci5D3SA!{S$5Di5E3SA!{T$5Ei5F2Q!sL%Fi5G2Q!sK%Gi5H2Q!sJ%Hi5I3Z96!wK$Ii5J3Z3!xZ%J!vd+!{5<K4C1!<Dj$5K!y0EL3GR3!sS$L!y0EM3AG!sS%M!sSEN3A!{3&!2,9Ci5O3A!#Gu$5O!t$EP3A!#HP$5P!sSEQ3A2!u&%Q!sSER3A18!sS$R!u&ES3A!w-&S!sSET3A!==0$5T!sSEU3A!}e&!/\SCi5V2A!tT%!#:QCi5W2A!tS%W!sREX3Ms!vW%X!sSEY2m!sR%Y!~E=!sR'Z2!z0&Z!sR?214Wi5[4MSh!|/%[i5\3MSK!s3$\i5]2W!s2%]i5^3M!#9O$5^i5_4H20'!s4$_i5`3H9!s3%`i5a4Hs1!s4%ai5b3EIT!s3$bpB013Qi5c4Hs1!zt%c!tl+!|y6!#?:'!2D3$!zFDp!#=x/!x;=d2AA!tL$d!w:Ee2AI!sR$e!sREf3SA_!sS$f!sSEg2S!t#%g!sREh2SU!sR$h!sREi3S!#R5$5i!sSEj2S!{i%j!sREk5Hs1!#5x%k!sUEl4Hs!BA`$5l!sTEm3U!u+&m!sSEn3U4!#4v$n!sSEo2U!uY%o!sREp3HAT!sS$p!y\=i5q1N!{7$qi5r3NUM!s3$ri5s3HP!v>%si5t3SA!tG%ti5u3MI!s@%ui5v3SZ!s3%vi5w3GR!s3%wi5x3FK!s3%xi5y3AG!s3%yi5z3J!#86%zi5{2J!s?%{i5|3J!#4t%|i5}3C8!#6X$}i5~3SV!#46$~i603GR!s3$60i613AG!s3%1i622K4!s2$2i632K3!s2$3i643K25!s3$4i653K2!sL%5i663K2!tN$66i673K2!sr%7i683K!#z1$68i693K19!s3$9i6:2K!s2%:i6;2K!ts$6;i6<2m!sq%<i6=2!v$%6=i6>2m!s|%>i6?2!u1&?o").
Qed.

(** +0xab8 -> ret on the real-stack path, then the post *)
Lemma post_real : forall R4 m4 R5 m5,
  PR m4 R4 ->
  BPOST (M0:=m4) (S:=S) (pb:=pb) (F:=s1 - 160) (s1:=s1) (spb:=s1 - 160) rr (getr R4 8) (getr R4 18) (getr R4 26)
    (getr R4 3) (getr R4 4) R5 m5 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R5 ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m5 s6a_rom) (mkst R' ra M' s6a_rom)
    /\ POST3 R' M'.
Proof.
  (*      (           ): the old proof used the Section hypothesis GSf (in its whole-context nlia); keep it in
     the proof term so this lemma's arity stays the old one *)
  pose proof GSf as GSf_keep; clear GSf_keep.
  intros R4 m4 R5 m5 [P_KC P8 P18 P26 P3 P4 P_B P_IM P_SA P_sv P_heap P_ag P_fk P_gr P_A P_C NUM]
         (B10 & (cnt & SV & IM5 & SVin5) & B8 & B18 & B26 & B27 & B2 & B3 & B4).
  pose proof NUM as N. unfold NUMr in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & _ & _ & _).
  assert (EIT : ITSTK_a = 4496) by reflexivity.
  assert (Gpb' : S + 136 <= pb <= S + 140) by (destruct Gpb; lia).
  destruct IM5 as (AG5 & GR5 & CW5 & LW5 & BW5 & CT5 & LT5 & BT5 & _ & _ & _ & CN5 & CB5 & _).
  pose proof (fun x Hx => rngR5 usp s1 S (ABase.al_fake L) pb x NUM Gpb' Hx) as Q5.
  assert (SA5 : SA m5) by (eapply SA_step; [exact P_SA | exact AG5 | intros x Hx; exact (proj1 (Q5 x Hx))]).
  assert (Husp : ATOP + 4096 <= usp - 4496 /\ usp <= 2 ^ 47 /\ usp mod 16 = 0) by lia.
  assert (W8 : getr R5 8 = zw usp) by (rewrite B8; exact P8).
  assert (W18 : getr R5 18 = zw 0) by (rewrite B18; exact P18).
  assert (W26 : getr R5 26 = zw ((s1 - 160) / 2 ^ 3 + 2147450880)) by (rewrite B26; exact P26).
  assert (SV5 : fcells s6a_segs (usp - 224) m5 (SAVEDi R)).
  { eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact P_sv | exact AG5 | | | lia | lia].
    - intros e He. pose proof (SAVEDi_rng R e He) as Hr. destruct e as [[o w] v]. cbv beta iota in *. split; lia.
    - intros x Hx. exact (proj1 (proj2 (Q5 x Hx))). }
  assert (MS5 : forall x : word, usp - 4496 <= bv_unsigned x < usp -> m5 x <> None)
    by (intros x Hx; apply GR5, P_gr, Gms; rewrite EIT; lia).
  assert (WK : Mem.wr_at s6a_segs M ((usp - 4496) / 2 ^ 3 + 2147450880) 562).
  { unfold stk_shw, shw in Gwk. rewrite EIT, shadow_of_div in Gwk. rewrite <- nshz_stk. rewrite EIT. exact Gwk. }
  pose proof (wr_at_mapped M _ 562 WK ltac:(change (2 ^ 3) with 8; nlia_k)) as MSK.
  assert (MSh5 : forall x : word, (s1 - 160) / 2 ^ 3 + 2147450880 <= bv_unsigned x < (s1 - 160) / 2 ^ 3 + 2147450880 + 20 ->
                   m5 x <> None).
  { intros x Hx. apply GR5, P_gr, MSK. change (2 ^ 3) with 8 in *. clear - Hx Hs1b Hs132 U16. nlia_k. }
  destruct (blk_EPr (usp:=usp) (regs0:=R) (ra:=ra) Husp G1 GRET R5 m5 (s1 - 160) W8 W18 W26 B27 ltac:(lia_k) ltac:(lia_k)
              ltac:(nlia_k) SV5 (fun x Hx => MS5 x ltac:(lia_k)) MSh5
              ltac:(change 4496 with ITSTK_a; exact FpU)
              (win_in RNG _ _ (s1 - 160) 160 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia))
              (win_sh RNG _ _ (s1 - 160) 20 FpUs ltac:(rewrite EIT; lia) ltac:(rewrite EIT; Z.div_mod_to_equations; lia)
                 ltac:(rewrite EIT; reflexivity) ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia) ltac:(lia_k)))
    as (R6 & m6 & Ms6 & E2 & Ekept & Efr & AG6 & GR6 & Z20).
  pose proof (fun x Hx => rngR6 usp s1 S (ABase.al_fake L) pb x NUM Hx) as Q6.
  assert (SA6 : SA m6) by (eapply SA_step; [exact SA5 | exact AG6 | intros x Hx; exact (proj1 (Q6 x Hx))]).
  destruct SA6 as (RT6 & _ & T1 & T2 & T3 & T4 & ZS6 & CL6 & MI6).
  exists R6, m6. split; [exact Ms6|].
  assert (S6 : forall x, in_franges [(s1 - 160, 8); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q6 x Hx))))).
  unfold POST3.
  split; [rewrite (Efr 10%bv) by reflexivity; exact B10|].
  split; [apply it_ret_cases|].
  split; [exact E2|].
  split.
  { apply (CalleeKits6_free.frame_of_keeps [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv it_clob_a R R6);
      [| vm_compute; reflexivity].
    intros k Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|[<-|Hk] ] ].
    - rewrite E2. symmetry. exact G2.
    - rewrite (Efr 3%bv) by reflexivity. rewrite B3. exact P3.
    - rewrite (Efr 4%bv) by reflexivity. rewrite B4. exact P4.
    - apply Ekept. unfold ep_kept. cbn [In]. first [ solve [ clear - Hk; tauto ] | tauto ]. }
  split; [exact CL6|].
  split; [eapply cells_keep; [exact CT5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cells_keep; [exact CW5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cell_keep; [exact CN5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [eapply cell_keep; [exact CB5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [exact LT5|]. split; [exact LW5|]. split; [exact BT5|]. split; [exact BW5|].
  split; [exact ret0_facts|].
  split; [intros x Hx; apply GR6, GR5, P_gr, Hx|].
  split.
  { fold areas3. fold FO3. eapply agree_out_trans; [eapply agree_out_trans; [exact P_ag|] |].
    - eapply agree_out_weaken; [exact AG5 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q5 x Hx))))].
    - eapply agree_out_weaken; [exact AG6 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q6 x Hx)))))]. }
  split.
  { fold areas3. eapply fk_out_trans; [eapply fk_out_trans; [exact P_fk|] |].
    - eapply fk_out_agree; [exact AG5|]. intros x _ Hx NW. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[] ] ] ] ] ] ] ];
        try (exfalso; apply NW; unfold areas3; cbn [in_franges]; lia).
      all: apply not_lbkeep_hi; [exact Glb | lia].
    - eapply fk_out_agree; [exact AG6|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[] ] ].
      + apply not_lbkeep_hi; [exact Glb | lia].
      + apply (not_lbkeep_stkshadow x (s1 - 160)); [exact Glb | lia | nlia_k
                                                   | change (2 ^ 3) with 8 in Hx; nlia_k]. }
  split.
  { destruct GSb as (b & Hb & Hb1 & Hb2).
    eapply heap_step; [eapply heap_step; [exact P_heap | exact AG5 | exact GR5 |] | exact AG6 | exact GR6 |].
    - unfold ITW. rewrite Forall_forall. intros p Hp. cbn [In] in Hp.
      repeat (destruct Hp as [<-|Hp]; [cbn [fst snd];
                first [ eapply acr_block; [exact Hb | lia | lia]
                      | apply acr_app; lia ] |]).
      destruct Hp.
    - constructor; [|constructor; [|constructor] ]; cbn [fst snd].
      + apply acr_app; lia.
      + rewrite <- shadow_of_div. apply acr_app_shadow; [lia | nlia_k | lia]. }
  split; [exact RT6|]. split; [exact MI6|]. split; [exact ZS6|].
  split.
  { (* [usp - 4496, s1 - 160) and [s1, usp) kept, [s1 - 160, s1) zeroed by the return path *)
    assert (PA : shz0 s6a_segs m6 (usp - 4496) (s1 - 160 - (usp - 4496))).
    { eapply shz0_keep; [eapply shz0_keep; [exact P_A | exact AG5 |] | exact AG6 |];
        rewrite shadow_of_div, nshz8 by (nlia_k); change (2 ^ 3) with 8; intros x Hx.
      - destruct (Q5 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k. }
    assert (PC : shz0 s6a_segs m6 s1 (usp - s1)).
    { eapply shz0_keep; [eapply shz0_keep; [exact P_C | exact AG5 |] | exact AG6 |];
        rewrite shadow_of_div, nshz8 by (nlia_k); change (2 ^ 3) with 8; intros x Hx.
      - destruct (Q5 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k. }
    assert (PF' : shz0 s6a_segs m6 (s1 - 160) 160).
    { replace 160 with (8 * 20) at 2 by lia. apply shz0_of_cells; [lia | nlia_k | lia | lia | exact Z20]. }
    unfold stk_shz0. rewrite EIT.
    assert (E1 : shz0 s6a_segs m6 (usp - 4496) (s1 - 160 - (usp - 4496) + 160)).
    { apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact PA |].
      replace (usp - 4496 + (s1 - 160 - (usp - 4496))) with (s1 - 160) by lia. exact PF'. }
    replace 4496 with (s1 - 160 - (usp - 4496) + 160 + (usp - s1)) at 2 by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact E1 |].
    replace (usp - 4496 + (s1 - 160 - (usp - 4496) + 160)) with s1 by lia. exact PC. }
  split.
  { unfold stk_shw, shw in *. eapply wr_at_grow; [exact Gwk | rewrite EIT, shadow_of_div; change (2 ^ 3) with 8; nlia_k |].
    intros x Hx. apply GR6, GR5, P_gr, Hx. }
  split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. exact T4.
Qed.

(** the whole call: the entry, __asan_stack_malloc_2, one of the two paths, the body, the return *)
Hypothesis G10 : getr R 10 = zw (Callee6i.cty6 ty).
Hypothesis G11 : getr R 11 = zw (S + 168 + 2 * lo).
Hypothesis G12 : getr R 12 = zw codes.
Hypothesis G13 : getr R 13 = zw (S + 160).
Hypothesis G14 : getr R 14 = zw pb.
Hypothesis G15 : getr R 15 = zw (S + 808).
Hypothesis GS1 : S + 7176 < 2 ^ 63.
Hypothesis Grod : rod6a_clear M.
Hypothesis Gtp : getr R 4 = zw RATP_A.
Hypothesis Gu1 : usp <= ABase.al_top L.
Hypothesis Gheap : AHEAPa L RNG st LB M.
Hypothesis Grt : rt_cellsA M.
Hypothesis Gmi : Mem.mem_inv s6a_segs M.
Hypothesis GzS : shz0 s6a_segs M S 7176.
Hypothesis Gtlb : shz s6a_segs M AddrA.d_inflate_table__lbase 62.
Hypothesis Gtle : shz s6a_segs M AddrA.d_inflate_table__lext 62.
Hypothesis Gtdb : shz0 s6a_segs M AddrA.d_inflate_table__dbase 64.
Hypothesis Gtde : shz0 s6a_segs M AddrA.d_inflate_table__dext 64.
Hypothesis HSM : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 2.

Lemma Epc0 : zw A6a_ITABLE = ((waddr! AddrA.f_inflate_table) : word).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma it_safe3 : it_safe ty lens lo codes tbl nx bits work = true.
Proof.
  destruct Glo as (L0 & L1 & L2).
  apply ItCovMain.it_safe_true.
  all: first [ exact L2 | exact GtyC | exact GtyD | exact Gbits | exact (proj1 Gnx)
             | rewrite Glt; exact (proj2 Gnx) | rewrite Glw; lia | rewrite Glw; lia | exact L0 | rewrite Gll; lia
             | intros s Hs; split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia] ].
Qed.

(* zlib 1.4 (                 ): the lens bound in the two-sided form ItPicA takes (through It6a_22.body_run) *)
Lemma GL15b : forall s, 0 <= s < codes -> 0 <= arr_get lens (lo + s) <= 15.
Proof.
  destruct Glo as (L0 & L1 & L2). intros s Hs.
  split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia].
Qed.

Lemma ITW_rod : forall F' x, AddrA.img_hi <= F' -> ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F' s1) x.
Proof.
  intros F' x HF Hx Hin. pose proof S_win as (W1 & _ & _). pose proof NUMr_of as N. unfold NUMr in N.
  unfold ROD6a_LO, ROD6a_HI in Hx. unfold ITW in Hin. cbn [in_franges] in Hin. destruct Gpb; lia.
Qed.

Lemma main3 : exists R' M', mstepsF s6a_segs RNG (mkst R (zw A6a_ITABLE) M s6a_rom) (mkst R' ra M' s6a_rom) /\ POST3 R' M'.
Proof.
  assert (SA0 : SA M) by exact (conj Grt (conj Grod (conj Gtlb (conj Gtle (conj Gtdb (conj Gtde (conj GzS (conj Gcl Gmi)))))))).
  destruct (it_seg0a (M:=M) (R:=R) (ty:=ty) (S:=S) (lo:=lo) (codes:=codes) (pb:=pb) (usp:=usp)
              G10 G11 G12 G13 G14 G15 G2 Gpb (conj GS0 GS1) Glo Gu0 Gu16 Gms Gak Grt FpI FpU)
    as (R1 & m1 & Ms1 & K1 & K2 & K8 & K10 & K20 & K19 & K21 & K22 & K24 & K25 & K4 & K9 & K3 & AG1 & GR1 & SV1 & C88).
  pose proof NUMr_of as N. unfold NUMr in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & _ & _ & _).
  assert (EIT : ITSTK_a = 4496) by reflexivity.
  assert (Q1 : forall x, in_franges [(usp - ITSTK_a, ITSTK_a)] x -> QA x)
    by (intros x Hx; rewrite EIT in Hx; exact (proj1 (rngR1 usp s1 S (ABase.al_fake L) pb x NUMr_of Hx))).
  assert (SA1 : SA m1) by (eapply SA_step; [exact SA0 | exact AG1 | exact Q1]).
  destruct SA1 as (RT1 & _ & _ & _ & _ & _ & _ & _ & MI1).
  assert (HP1 : AHEAPa L RNG st LB m1).
  { eapply heap_step; [exact Gheap | exact AG1 | exact GR1 |]. constructor; [|constructor]. cbn [fst snd].
    apply acr_app; rewrite EIT; lia. }
  assert (SZ1 : stk_shz0 s6a_segs m1 s1 SM_STK).
  { unfold stk_shz0, SM_STK.
    assert (P0 : shz0 s6a_segs M (s1 - 4096) 4096).
    { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
      apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4496) 4496); [lia | lia | lia | lia | lia | exact Gzk]. }
    eapply shz0_keep; [exact P0 | exact AG1 |]. rewrite shadow_of_div, nshz8 by (nlia_k).
    change (2 ^ 3) with 8. intros x Hx. rewrite EIT in Hx. cbn [in_franges] in Hx.
    clear - Hx Hs1b Hs132 U16 U0 HAT. nlia_k. }
  assert (RO : ret_ok (zw IT_SMRET)) by (apply ret_ok_even; unfold IT_SMRET; rewrite u_zw_small by lia; reflexivity).
  destruct RT1 as (SB1 & UA1 & _).
  destruct (HSM L RNG st LB m1 R1 s1 160 (zw IT_SMRET) ltac:(right; right; left; reflexivity) HP1 UA1 SB1 MI1
              ltac:(unfold SM_STK; lia) ltac:(lia_k) SZ1
              ltac:(intros x Hx; unfold SM_STK in Hx; apply GR1, Gms; rewrite EIT; lia)
              ltac:(change (AFake_iface.fk_fsize 2) with 256; lia) RO K1 K2 (eq_trans K4 Gtp) K10
              FpI FpK (win_in RNG _ _ (s1 - SM_STK) SM_STK FpU ltac:(rewrite EIT; unfold SM_STK; lia)
                         ltac:(rewrite EIT; unfold SM_STK; lia)))
    as (R2 & m2 & F & Ms2 & J10 & J2 & Jfr & AG2 & FK2 & GR2 & SZ2 & MI2 & [[F0 HP2] | (FP0 & F64 & FW & HP2 & SZF & SHW &
          (j0 & j1 & j2 & junk & RWC) & PL1 & PL2 & PL3 & PAP & WFL)]).
  - (* the real stack *)
    subst F.
    destruct (pre_real R1 m1 R2 m2 K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88 J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0 HP2)
      as (R4 & m4 & Ms4 & PRr).
    pose proof PRr as [P_KC _ _ _ _ _ P_B P_IM P_SA _ _ _ _ _ _ _ _].
    destruct P_SA as (_ & Rod4 & T1 & T2 & T3 & T4 & _).
    assert (FPIr : itfp RNG S (s1 - 160) s1).
    { constructor; [exact FpS | exact FpSs | | | | exact FpI | exact FpT].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia.
      - apply (win_sh RNG _ _ _ _ FpUs); rewrite ?EIT; first [reflexivity | Z.div_mod_to_equations; lia].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia. }
    destruct (@body_run fx m4 S lo codes pb (s1 - 160) s1 (s1 - 160) (Callee6i.cty6 ty) lens P_B ty nx bits tbl work
                Rod4 (fun x Hx => ITW_rod (s1 - 160) x ltac:(lia_k) Hx) T1 T2 T3 T4 eq_refl Gnx Glw Glt Gll Gbits it_safe3 (proj2 (proj2 Glo)) GL15b GtyC
                RNG FPIr R4 m4 P_KC P_IM)
      as (R5 & m5 & Ms5 & BP).
    destruct (post_real R4 m4 R5 m5 PRr BP) as (R' & M' & Ms6 & HP).
    exists R', M'. split; [|exact HP].
    rewrite Epc0. eapply mstepsF_trans; [exact Ms1|]. eapply mstepsF_trans; [exact Ms2|].
    eapply mstepsF_trans; [exact Ms4|]. eapply mstepsF_trans; [exact Ms5 | exact Ms6].
  - (* the fake frame *)
    change (AFake_iface.fk_fsize 2) with 256 in *.
    set (FL := AFake_iface.fflag L 2 F) in *.
    assert (NUMF : NUMf usp s1 S (ABase.al_fake L) F FL).
    { pose proof NUMr_of as N. unfold NUMr, NUMf in *. unfold AFake_iface.FAKESZ in *. lia. }
    destruct (pre_fake R1 m1 R2 m2 F FL K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88 J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0
                NUMF FW HP2 SHW (proj2 RWC) (flag_cell m2 F j0 j1 j2 junk FL RWC) PAP WFL)
      as (R4 & m4 & Ms4 & PFf).
    pose proof PFf as [P_KC _ _ _ _ _ P_B P_IM P_SA _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct P_SA as (_ & Rod4 & T1 & T2 & T3 & T4 & _).
    assert (FPIf : itfp RNG S F s1).
    { pose proof NUMF as N. unfold NUMf in N. unfold AFake_iface.FAKESZ in *.
      constructor; [exact FpS | exact FpSs | | | | exact FpI | exact FpT].
      - apply (fk_in RNG L); [exact FpK | lia | unfold AFake_iface.FAKESZ; lia].
      - apply (fk_sh RNG L); [exact FpK | unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia | lia
                              | unfold AFake_iface.FAKESZ; lia | lia].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia. }
    destruct (@body_run fx m4 S lo codes pb F s1 s1 (Callee6i.cty6 ty) lens P_B ty nx bits tbl work
                Rod4 (fun x Hx => ITW_rod F x ltac:(unfold AFake_iface.FAKESZ in *; lia) Hx) T1 T2 T3 T4 eq_refl Gnx Glw Glt Gll
                Gbits it_safe3 (proj2 (proj2 Glo)) GL15b GtyC RNG FPIf R4 m4 P_KC P_IM)
      as (R5 & m5 & Ms5 & BP).
    destruct (post_fake R4 m4 F FL R5 m5 PFf eq_refl BP) as (R' & M' & Ms6 & HP).
    exists R', M'. split; [|exact HP].
    rewrite Epc0. eapply mstepsF_trans; [exact Ms1|]. eapply mstepsF_trans; [exact Ms2|].
    eapply mstepsF_trans; [exact Ms4|]. eapply mstepsF_trans; [exact Ms5 | exact Ms6].
Qed.

End Main.
End FXG.
