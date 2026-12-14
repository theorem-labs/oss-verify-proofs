(* EDITION 2 (                    ,                     ;                       /       ; SUPERSEDES                                 ):
   the site Sites/deflatePending_siteO_r2 ed.1 is unprovable (           the call law's slice_okA needs writable shadow around
   the two cells); this edition calls its ED.3 (         ,         ): ed.1 + the locals band's shw premise + the cells' lower
   bound ac_fr F + 64. Changes: (1) one more Section hypothesis FKSHW (         's Sp/A1_callA text word for word, as
           's Sp/A_fkbandA); (2) the lemma band_shw9 (the band's shw at a call memory: the heap conjunct of MemInvAo, then
   A_fkbandA.fkband_actxA; no wmono); (3) one premise bullet at each of the two deflatePending calls (exact band_shw9 ..); the
   ed.3 bound is met by the calls' existing lia bullets (pp / pb = ac_fr F + 176 / + 192); (4) three Require lines (AsanEmbed,
   AsanW.AImg, Sp.A_fkbandA). Everything else byte-identical to ed.1. *)
(*                      (             ): the CORE of row AU_A09, def_prime_A_r2_core = ArmStmtA.arm_stmtA 9 at the FREE
   librep / hp (the row D17b/DUAU/Tr2/Seg/AU_A09_proof.v takes the AU instance). Tree path D17b/DUAU/Tr2/Seg/AU_A09_core.v.
   My UBSan U_A09's route in the AU vocabulary, in stages: X (+0xfa0 re-poison, the accounting tail's rc clamp), N (the note),
   P (the join +0xf1c, deflatePrime, the second deflatePending), RS (deflateReset; dsl_hset after a Z_OK reset), MN (want_def
   NULL), MS (the stores at +0xea4, the first deflatePending, the reset test), and the top (hn := 0, want_def ED.3, the three
   dsl_u8 calls by A8_axA.ax8A_u8c and AU_A02_proof.ax8A_u8M). The arm's frame cells ride in fr9 (AU_A09_lib's f9 plus the hn
   word, pend360.i / pbits.i and their shadow bytes). Section hypotheses: the A_minvA / A1_fkwA laws, the sites (R3 /     ),
   the op Z9 (   ), and four representation facts at the free librep (HN_CLEAR, FIRST_DEF, LR_HP_SOME, DEF_UNUSED) that the
   row discharges at the AU instance. *)
From Stdlib Require Import Strings.String.   (* first: List's names (length, ...) below win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame RTlsA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_minvA A1_fkwA RelroLawsA A_hnslotA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_post_r2 acct_tailK_r2 note_siteA_r2
  deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepDefA ArmKitM2A ASpPres A_ksiteA AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From LinuxProcessSemantics.Common Require AsanPlanSound2.   (* Z_to_le_bytes_to_Z (the model's round trip) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require A9_lem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS A8_axA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad DslPrimD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_walk.   (* edition 2,          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_lib.
(* ed.2: FKSHW's vocabulary and         's band kit (deflatePending_siteO_r2 ed.2's locals-band premise) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_fkbandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AU_A09_core () := KReplay.lz_vm "##~OI;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr28ArmStmtA5actxA00I47Corelib7Numbers7BinNums1Z00C!tDr8actx_okA!tE,4Init5Logic2eq!tAu5ac_s1!s|xp!u<9or!u<vwinV!vT93and00C56Stdlib6ZArith6BinInt1Z2le!sB<3addK!xo?2!sD=8positive!sKI1!sKG3!u<>tC=!vqh3Seg;AU_A09_core5Core97fr9_rngC!w$8not!x?j7ShadowA9s!s-$_of!uM~e9<frame9_facts!u9kLayoutA8amem!vR$!|jvfr!xy<6modulo!zv@1!{Y=pow!#5+ulientAC9!t#Z3Lib8RunConst4ATOP!vswlo!s|s;ARM_STACK_A!u$wabC4!x7&5Lists4List2In!#5`19Datatypes4prod00!wP\4Spec8AsanCtrl4aptr!uOs6ac_buf!xPxbC<!s|h5AsanW5ABase6al_top!t~s4ac_L!t}v4ablk!s~v7al_fake!t%p;AFake_iface6FAKESZI!x0wblock!#B;xf!w3yb_addr!t%zsize!#EY9x00K!wH}1!t&ykind02!zX|8fk_fsize!yVs7A_V_OFF!#=$sA_V_SIZE!v1j3D6A9FrameOccA7sm_free!#9{<list00K!sFA2!{Cv:AMALLOC_PC!tLB1!#6ywl_U!x:s3V!#?Bt9!x0&2!t$t;atraces_ok!#D=i:ATOP_range!swi8!sw$MIN!supAX!#L8y2AM=!#4-&_2048!#IR;>pow_pos_nonneg!#8/74True!#S5=:pow!sf&!#EQ'9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_mod!#K\<mul!sC=div!sC<=mod!uj$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!vD5:ZM!s1';!tV%!x|$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#8%<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE1!t?D3Op2!spG2K!v=A1!sF<6option02!wF<8B!ul&C!yo@CZ!sT$Checker_soundK!#CX8q01!x==bool!#=@>!sF$1!tZA=!tZ0C!{,<4f!yp5!ts%5False!ym8!|[;2!x<D5Psatz06!sOK5!sOK7!sOK!y>=3nat!sEC1!v+N1!#3a?3!sD@!}cG7!|JI!}_F5!t<F5!t<I!sqG6!sJF3!|G9or0!#jVs8ab3!#O?$!t#wsize!#FUu9in!#B^$s!t'p=AMalloc!#Mz$3aci!#\Xtlib_w!xM83a!#:F9!~$84!{?>3Pol!#lN>1Z!#9JF7!sg>N!#313!za,!s@:ex01!#EgzFAA!#fp%_!#l5%fk!#4ZM3!#m{78eq_ind_!|$k!#n$&3SHB!t?86!t?%!#S$jSeg:!vC&lib4sho!#Hw<6of_na!#pbr4nshz!uEy5nshz8!yf}B!yf2stk!wz89False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
Module W9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_walk.
Module L9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.
Module FA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module LAW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module ACP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.

Lemma AU9_ENTRY_arm : W9.AU9_ENTRY = A_ARM_ENTRY 9. Proof. vm_compute. reflexivity. Qed.
Lemma AU9_ACCT_clamp : W9.AU9_ACCT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
Proof. vm_compute. reflexivity. Qed.

(** a byte of memory outside a munch window, with writability kept *)
Lemma keep_of_munch9 : forall W (m m' : mem) x, munch W m m' -> wmono psegs m m' -> 0 <= x < 2^64 -> outside W x ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
  /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None).
Proof.
  intros W m m' x MU WM Hx HO. split; [| exact (WM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x))]. apply MU.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Hx. exact HO.
Qed.

(** f9_rng with every shadow address written over fr / 8 and s1 / 8 (linear: no division but those two) *)
Lemma f9_rng_lin : forall F x, L9.f9_rng F x ->
  (ac_s1 F + 112 <= x < ac_s1 F + 176) \/ (ac_s1 F + 232 <= x < ac_s1 F + 240) \/ (ac_s1 F + 360 <= x < ac_s1 F + 368)
  \/ (ac_s1 F + 512 <= x < ac_s1 F + 536)
  \/ (ac_fr F + 32 <= x < ac_fr F + 176) \/ (ac_fr F + 180 <= x < ac_fr F + 192) \/ (ac_fr F + 196 <= x < ac_fr F + 480)
  \/ (ac_fr F / 8 + 2147450880 + 4 <= x < ac_fr F / 8 + 2147450880 + 22) \/ x = ac_fr F / 8 + 2147450880 + 23
  \/ (ac_fr F / 8 + 2147450880 + 25 <= x < ac_fr F / 8 + 2147450880 + 60)
  \/ (ac_s1 F / 8 + 14 + 2147450880 <= x < ac_s1 F / 8 + 14 + 2147450880 + 8) \/ x = ac_s1 F / 8 + 29 + 2147450880
  \/ x = ac_s1 F / 8 + 45 + 2147450880
  \/ (ac_s1 F / 8 + 64 + 2147450880 <= x < ac_s1 F / 8 + 64 + 2147450880 + 3).
Proof.
  intros F x R. unfold L9.f9_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R.
  rewrite !Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R.
  replace ((ac_s1 F + 112) / 8) with (ac_s1 F / 8 + 14) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 232) / 8) with (ac_s1 F / 8 + 29) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 360) / 8) with (ac_s1 F / 8 + 45) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 512) / 8) with (ac_s1 F / 8 + 64) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  exact R.
Qed.

Section Core9.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the slots arm 9 reads: &pending360.i, &pbits.i (run 2, words 1 and 2) and F + 160 (run 4, word 0) *)
  Lemma slots9 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 184) [C8 (wz (ac_fr F + 176)); C8 (wz (ac_fr F + 192))]
    /\ rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (s & CTX & _ & R2 & _ & R4).
    unfold slots_ctxA in CTX. cbv zeta in CTX.
    destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E184 & E192
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E368 & _).
    unfold SF.wcells, SF.slotsA_run2, SF.slotsA_run4, SF.A_SLOT_RUN2, SF.A_SLOT_RUN4 in R2, R4. cbn [map] in R2, R4.
    match type of R2 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?rest) =>
      change (c0 :: c1 :: c2 :: rest) with ([c0] ++ [c1; c2] ++ rest) in R2 end.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R2. destruct R2 as [_ R2].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R2. destruct R2 as [R2 _].
    match type of R4 with rw_cells _ _ _ (?c0 :: ?rest) => change (c0 :: rest) with ([c0] ++ rest) in R4 end.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R4. destruct R4 as [R4 _].
    rewrite E184, E192 in R2. rewrite E368 in R4.
    change (Z.of_nat (cells_size [C8 (wz (SF.ta_dlen37 s))])) with 8 in R2.
    replace (ac_s1 F + 176 + 8) with (ac_s1 F + 184) in R2 by lia.
    split; [exact R2| exact R4].
  Qed.

  (** the slots ride through a step that keeps [s1, s1 + 480) *)
  Lemma pslots9_keep : forall F (m m' : mem), 0 <= ac_s1 F -> ac_s1 F + 480 <= 2^64 ->
    (forall x, ac_s1 F <= x < ac_s1 F + 480 ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
    pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' S0 S64 K (s & SC & R1 & R2 & R3 & R4).
    pose proof (SF.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4 in *.
    assert (RK : forall A cs, rw_cells psegs m A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 480 ->
                 rw_cells psegs m' A cs).
    { intros A cs H L1 L2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
      intros x Hx. destruct (K x ltac:(lia)) as [E W].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
    unfold slots_cellsA, SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4.
    split; [eapply RK; [exact R1| lia| rewrite Z1; lia]|].
    split; [eapply RK; [exact R2| lia| rewrite Z2; lia]|].
    split; [eapply RK; [exact R3| lia| rewrite Z3; lia]| eapply RK; [exact R4| lia| rewrite Z4; lia]].
  Qed.

  (** the frame facts arm 9's walk takes, from the context *)
  Lemma frame9_facts : forall F, actx_okA F -> ac_s1 F = ac_sp F ->
    LayoutA.amem_rng (ac_fr F) 1568 /\ ac_fr F mod 8 = 0 /\ LayoutA.amem_rng (ac_s1 F) 536
    /\ (ac_fr F + 1568 <= ac_s1 F \/ ac_s1 F + 536 <= ac_fr F) /\ ac_s1 F mod 32 = 0 /\ ac_fr F mod 32 = 0
    /\ 0 <= ac_s1 F /\ ac_s1 F + 536 <= 2^47 /\ 0 <= ac_fr F /\ ac_fr F + 2048 <= 2^47 /\ 17594333495296 <= ac_s1 F.
  Proof.
    intros F AOK S1.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply AM.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    unfold ARM_STACK_A in ALS. rewrite S1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    assert (FL : (0 <= ac_fr F /\ ac_fr F + 1568 <= 2147450880) \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1568 <= 2 ^ 47))
      by (destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia).
    assert (FH : 0 <= ac_fr F /\ ac_fr F + 2048 <= 2 ^ 47 /\ ac_fr F + 1568 <= ac_sp F)
      by (destruct BK as [[B1 B2]|[B1 B2]]; lia).
    split; [exact FL|]. split; [lia|]. split; [right; lia|]. split; [left; lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
  Qed.
  (** the arm's frame cells after +0xea4: the slots, f9, the hn word and its shadow byte, pend360.i / pbits.i and their
      shadow bytes *)
  Definition fr9 (F : actxA) (m : mem) (hw pe pb : word) (b22 b24 : byte) : Prop :=
    pslotsA F m /\ L9.f9 F m /\ rw_cells psegs m (ac_s1 F + 504) [C8 hw]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8
    /\ rw_cells psegs m (ac_fr F + 176) [C4 pe] /\ rw_cells psegs m (ac_fr F + 192) [C4 pb]
    /\ rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] /\ rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24].
  Definition fr9_rng (F : actxA) (x : Z) : Prop :=
    L9.f9_rng F x \/ (ac_s1 F <= x < ac_s1 F + 480) \/ (ac_s1 F + 504 <= x < ac_s1 F + 512) \/ x = SHO (ac_s1 F + 504)
    \/ (ac_fr F + 176 <= x < ac_fr F + 180) \/ (ac_fr F + 192 <= x < ac_fr F + 196) \/ x = SHO (ac_fr F) + 22
    \/ x = SHO (ac_fr F) + 24.

  Lemma fr9_keep : forall F (m m' : mem) hw pe pb b22 b24, actx_okA F -> ac_s1 F = ac_sp F ->
    (forall x, 0 <= x < 2^64 -> fr9_rng F x ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
    fr9 F m hw pe pb b22 b24 -> fr9 F m' hw pe pb b22 b24.
  Proof.
    intros F m m' hw pe pb b22 b24 AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
    assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
    assert (RK : forall A cs, rw_cells psegs m A cs ->
                 (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x) -> rw_cells psegs m' A cs).
    { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
      intros x Hx. destruct (R x Hx) as [XB XR]. destruct (K x XB XR) as [E W].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
    split; [eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia]|].
    split; [eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]; intros x Hx R; apply K; [exact Hx| left; exact R]|].
    split; [eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| right; right; left; lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
    assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
      by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
    split.
    { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
      apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia))). }
    split.
    { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
      apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia))). }
    split; [eapply RK; [exact PE|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| do 4 right; left; lia]|].
    split; [eapply RK; [exact PB|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| do 5 right; left; lia]|].
    split; [eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [clear - Hx SF DB; lia| do 6 right; left; lia]|].
    eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [clear - Hx SF DB; lia| do 7 right; lia].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Local Ltac shz_rng R :=
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.nshz8 by lia;
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.sho8 by lia;
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.sho8 in R by lia;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia.

  (** every frame address of arm 9 but the hn word and its shadow byte is a client address of a window inside V's and the
      hn word's *)
  Lemma fr9_client : forall F (W : Z -> Prop) x, actx_okA F -> ac_s1 F = ac_sp F ->
    (forall a, W a -> winVA F a \/ (ac_s1 F + 504 <= a < ac_s1 F + 512)) ->
    fr9_rng F x -> ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) -> x <> SHO (ac_s1 F + 504) -> aclientA AI F W x.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AU_A09_core ()) [] "#>/rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g001HS10p-0pB1000Q1!s:$fS11p,2rcf2O2g003?S12!sB%3YS13f3O1g004oS14f3O1O3Q10f4f0!s=$6ES15g006_S16f6f1!sj$85S17g008PS18g008lS19Q13f6!s[$9IS1:g009gS1;Q!s%$g00:LS1<Q!s%-g00;1S1=O1O1S1>O1S1?!s2%@O1!s$%S1AO2S1B!tF&;VS1Cf1Q!t;+Q1:Q!t1'!s%7!t&&DO1S1EO1S1FO1S1GO1S1H!t0'IO1S1JO2S1KO2O2O2!v]%i201apB1120g00<2f5f3!tS$=WS1LQ17Q18Q1Bf4O2Q1Cf4Q!se&1Q1LQ!w$$f5g00>0S1M!u#&7O1Q1AO2O1O!w;%?If8f5f4O3Q!vn$A3S1Ng00BKS1Of8!uV9<!s21!uY&PO1S1QO1S1RO1S1S!s<%T!vg,UO2!u'$!xj&CaS1VQ!t4-!v=$W!uX$DAS1X!tb$Q1NQ13!tX5!x0%F!t+'!t0%Y!t0&5!v8$9!t'+!tH$!sk$O2!sA'!sz&YO2S1Z!sP&O2!tq-Q1V!tH/!wy$[O2Q!tg+!sK+!t4&!sC08Q1X!tB-!s8%Zg00D_!u?'!vV&\!s6$!zV/!sB,]O1S1^O1S1_O1S1`O1S1aO2S1b!s{,X!u3+!s8'9Q!x&4I!sv%cO1S1dO2Q!sg%8!z|C!s%5<!s%R!s\%!tF$eO1S1f!wx/!s$WS1g!vv+!s$7!yJ'Of9!xi+!ws1!s>$W!ws/!yy$9!x}&!yX3!sm,!sJ$!yX/!sY'S1h!sP&!yX79!y34!t[3!yP89!xA/hQ!xa49!xa4!sr$!xL0g!so+!s$5g00E<S1ip,2rcp,2AIf:f9f8O5f0!v`&;!v`:<!v`9<!v`:<!v`-<!v`1!sY'S1j!sP&!v`7<!v`?<!v`<<!v@/j!v`5<!v`4<!v`9<!v`9!tX3=!v59=!v5:=!v5-=!v51!sY'S1k!sP&!v57=!v5?=!v5<=!um/k!v55=!v54=!v59=!v57Q!yh0>f=f<!yh%!tj-?!vG9@!vG:@!vG-@!vG1!sY'S1l!sP&!vG7@!vG?@!vG<@!v#/l!vG5@!vG4@!vG9@!vG9!un'A!un:A!un-A!un1!sY'S1m!sP&!un7A!un?A!un<A!uN/m!un5A!un4A!un9A!un5!y51BfAf@!#3w'3fC!v$:D!v$-D!v$1D!v$+n!sP&!v$7D!v$?D!v$<D!u`/n!v$5D!v$4D!v$9D!v$7!uZ1E!uZ-E!uZ1E!uZ+o!sP&!uZ7E!uZ?E!uZ<E!u:/o!uZ5E!uZ4E!uZ9E!uZ3!xZ1FfEfD!xZ%!ul-G!ul-G!ul1G!x{+!sM$!ui7H!ui?H!ui<H!uI2!so&Y!uI+!uu-!sR3!s~&!uu5H!uu5!t{1I!t{?I!t{<I!t{4I!t{<!sR3!s~&!t{5I!t{1!wp1JfIfH!#7[13fK!u5?L!u5<L!u54L!u5<!sR3!s~&!u55L!u53!t\1M!t\<M!t\4M!t\<!sR3!s~&!t\5M!t\/!vi1NfMfL!#;F3O!tn<P!tn4P!tn<!sR3!s8$!tn7P!tn1!t=-Q!t=4Q!t=<!sR3!s8$!t=7Q!t=,!v'1RfQfP!v'%!tO'S!tO4T!tO<T!tO4T!tO9T!tO/!t%-U!t%<U!t%4U!t%9U!t%'!uP1VfUfT!uP+!t;$W!t;<X!t;4X!t;9X!t;,!se-Y!se4Y!se9!sO$!tx3ZfYfX!wJ/Of[!sw4\!sw9\O1!vr2Of]!sQ9]!sz%!tH/^f]f\!vB/Of_!sc9`O1O2f^Q!#[}&a!tB&!|P+4fb!|P79g00FUS1p!s]$O!#R^$eO1S1qO2S1rg00G`S1sfb!uh2!s8$g00I6S1tO2!t/&!sI0!tA&YO2g00JRS1u!sI1!s5$!xZ,!~K-!ty3g00KhS1vg00L?S1wQ1wg00L_Q10O2!s'$S1xg00MkS1y!tg&OBS1z!t?$!uc+4!sA&PXS1{g00R2S1|!sI$!td%g00SGS1}!v&$g00T_S1~Q!sI'S20Q19Q20g00V:S21O2!tk'WZS22Q1vQ22f0g00Y6S23fc!tJ%!su+ZLS24f1O1!sm$!s0$g00[gS25f!tQ$O3S26!#]_&11bpB1121!t1%]BS27!v@$0!uE$vQ22g00]\S28g00_8S29f0O1Q1Ofc!t#$`TS2:f0!tS$!t\,!xb&b6g00cNS2;O2S2<Q!sP&2S2=O2i221cpB0122!v6'dgS2>!v%&Q23!wh%!#Yz$!#Yn$2?!w-&vg00fDS2@Q1!#bl$fdS2A!#]V$gDS2BQ!s4$!#Y=,!#XD'!#XM-<!s57EO1S2C!t>%DO1S2E!#XC<g00hbS2F!tU$O3O3S2Gg00iBS2H!xB-I!u,'Q!u$&!tm&2BQ!sb+S2JQ!sO+Ng00jZS2K!v%%;!{6,!#[^I!ue2S!u9=!s$,S2LQ!t@%!|p/!tR0!|k-!wp5!|U+knS2M!sD22?O3g00mHS2N!v8+!#;D+!s$=!#4[0cfbfa!#=N14fd!#3|6rQ1sfe!#3X3eO1Q!#3S&!sD3!s8$!#8l%u!sD1!s5$!#3N7e!tK4vQ1xQ1y!s@%z!sn$!~}-!s<${Q1|!s?$!t1'!}w%Q!~i%!s?$S2O!wF$OQ!~d+Q!~_,Q23ff!},%!~+&!~#+Q!}z4Q28Q!}p,fO1Q!}k/!sm&=O2!}E-!xN&e!x0%e!x0&Q!{+2GQ!{N%!u#&P!sH5JQ!s<+NQ2K!sp%!{6,!z1%e!z14!sM,!wN-!ta4!w8'!z+%!tz3!z#%e!z#M!yN-f!yN4f!yN-!sD3!s8$!yN+!sD0!s5$!yN8f!yN<!s@$z!w^&!yN+f!yN+f!yN;!s?$S2Q!vc$Q!yN<g!yNYg!yN2g!yN>!yz$!yq$!yN@!u#&R!yN8R!yN/f!yN7f!yN4!sM,!wN-!ta4!yN1!tz3!yN%f!yNI!#4M0gfffe!#B&'!y`$h!y`4i!y`-i!y`4i!y`-!sD0!s5$!y`8i!y`<!s@$z!sn$!y`-i!y`+i!y`;!s?$S2S!vu$S!y`<j!y`Yj!y`2j!y`>i!wd%i!y`B!u#&T!y`8T!y`/i!y`7i!y`4!sM,!wN-!ta4!y`1!tz3!y`%i!y`K!y:-j!y:-j!y:4j!y:-!sD0!s5$!y:8j!y:<!s@$z!wJ&!y:+j!y:+j!y:;!s?$S2U!vO$U!y:<k!y:Yk!y:2k!y:>!yf$!y]$!y:@!u#&V!y:8V!y:/j!y:7j!y:4!sM,!wN-!ta4!y:1!tz3!y:%j!y:G!#3r0kfjfi!#Nv-sfl!yL-l!yL4m!yL-m!yL1m!yL:m!yL<!s@$z!sn$!yL-m!yL+m!yL;!s?$S2W!va$W!yL<n!yLYn!yL2n!yL>m!wP%m!yLB!u#&X!yL8X!yL/m!yL7m!yL4!sM,!wN-!ta4!yL1!tz3!yL%m!yLI!xr-n!xr-n!xr1n!xr:n!xr<!s@$z!w&&!xr+n!xr+n!xr;!s?$S2Y!v/$Y!xr<o!xrYo!xr2o!xr>!yF$!y=$!xr@!u#&Z!xr8Z!xr/n!xr7n!xr4!sM,!wN-!ta4!xr1!tz3!xr%n!xrE!#3>0ofnfm!#3>-4fp!y+-p!y+1q!y+:q!y+<!s@$zfq!y+1q!y++q!y+;!s?$S2[!vA$[!y+<r!y+Yr!y+2r!y+>q!w0%q!y+B!u#&\!y+8\!y+/q!y+7q!y+4!sM,u!sD,!ta4!y+1!tz3!y+%q!y+G!xR'r!xR:r!xR<!s@$z!vb&!xR+r!xR+r!xR;!s?$S2]!ug$]!xR<s!xRYs!xR2s!xR>!x~$!xu$!xR@!u#&^!xR8^!xR/r!xR7r!xR4!sM,u!sD,!ta4!xR1!tz3!xR%r!xRC!~V1sfrfq!~V+uft!xd:u!xd<!s@$zfu!xd1u!xd+u!xd;!s?$S2_!uy$_!xd<v!xdYv!xd2v!xd>u!vh%u!xdB!u#&`!xd8`!xd/u!xd7u!xd4!sM,u!sD,!ta4!xd1!tz3!xd%u!xdE!x>1v!x><!s@$z!vN&!x>+v!x>+v!x>;!s?$S2a!uS$a!x><w!x>Yw!x>2w!x>>!xj$!xa$!x>@!u#&b!x>8b!x>/v!x>7v!x>4!sM,u!sD,!ta4!x>1!tz3!x>%v!x>A!}z1wfvfu!#zU3x!xP<y!xP%y!xP1y!xP+y!xP;!s?$S2c!ue$c!xP<z!xPYz!xP2z!xP>y!vT%y!xPB!u#&d!xP8d!xP/y!xP7y!xP4!sM,u!sD,!ta4!xP1!tz3!xP%y!xPC!ww-z!ww%z!ww1z!ww+z!ww;!s?$S2e!u4$e!ww<{!wwY{!ww2{!ww>!xK$!xB$!ww@!u#&f!ww8f!ww/z!ww7z!ww4!sM,u!sD,!ta4!ww1!tz3!ww%z!ww?!}G1{fzfy!}G%!x1'|!x1%|!x11}!x1+}!x1;!s?$S2g!uF$g!x1<~!x1Y~!x12~!x1>}!v5%}!x1B!u#&h!x18h!x1/}!x17}!x14!sM,u!sD,!ta4!x11!tz3!x1%}!x1A!w\'~!w\+~!w\;!s?$S2i!tq$i!w\;p+01@!w_X!s`&!wb/!ss-!we8!x9$!x0$!we@!u0&j!we8j!we/~!we7~!we4!sM,u!sD,!ta4!we1!tz3!we%~!we=!|n0!v$$f~f}!#F6'4p+01A!w}'!s3&!x$8p+01B!uy%k!u7$k!x'?C!x'\C!x'5C!x'=!td&!sO&B!x1A!u9-l!x48l!x4-!sv+!x72!sk'!x:0!sS1u!sJ0!tv:!xF0!u=:!xL$!u++!xO;!wo6!$&N%m!tl$m!wo?D!wo\D!wo5D!woAC!uX+C!woE!u9&n!wo8n!wo2C!wo:C!wo7C!wo1C!wo4!tv1!wo4!u=6!wo+C!wo;!}>4D!sU$p!xK$!}D$!x23E!uw%o!u/$o!x2?G!x2\G!x25G!x2AF!us+F!x2EF!u9%p!x28p!x22F!x2:F!x27F!x21F!x24!tv1!x24!u=6!x2+F!x2=!wC6H!wC\H!wC5H!wCAG!u++G!wCEG!wC%q!wC8q!wC2G!wC:G!wC7G!wC1G!wC4!tv1!wC4!u=6!wC+G!wC9!|M4H!sS$p!wu$5f0!w^5J!w^\K!w^5K!w^AJ!uG+J!w^EJ!w^%r!w^8r!w^2J!w^:J!w^7J!w^1J!w^4!tv1!w^4!u=6!w^+J!w^;!vpGL!vp5L!vpAK!tY+K!vpEK!vp%s!vp8s!vp2K!vp:K!vp7K!vp1K!vp4!tv1!vp4!u=6!vp+K!vp7!{N4L!sQ$p!wH$!{N$!w3DN!w35N!w3AN!tt+N!w3EN!w3%t!w38t!w32N!w3:N!w37N!w31N!w34!tv1!w34!u=6!w3+N!w38!vkEP!vk5P!vk2!wy4Pp+0!wQ'5f1!t-@R!t-5R!t-+!s]31!s]+S!s]%1!s]-S!s2$18Q!$IP$!#I;%!ti2T!sP$!t4%!#Sl%!t++3!t++U!t+%3!t+-U!t+14O!%'n$nd!t-$O1!x:%g0105Q!$Pg'O!$Qc$!s5'g011DO2O2g012Sf6g014;Q1\Q1aO2S2uQ1CQ1XQ1\!s^&X!s?$!s<'bO2!#7q'000S2v!sK'\O2S2wg014cS2xg015?!s|%f1O3pB0000i232Ha!wv$3S2yQ2wQ2x!sf'!t$/!sF$zg015cS2{!#M6%ZO!#aG&!sW%!s;'!s8,[O2S2|!s4'V!sI&\!s^&!u01Q2{Q1!vs$[!sF$fvO3Q!sc03!sc7!s]$O!s@,fo!s]3!sC$]!s]<!s@$Wfp!x6%1XQ1WO2S2}!sh3^!sN$!sh,g016TS2~!sE2!%/d'Q1W!}B$S30O1S31!s<'!sT$_O1Q19g0175S32Q1Wg017RS33!sF/!t;$!tO,!s:,O3!tQ+7oS34!sG2!y1'WO2S35!#3U&!uA-`!sO&S36!sT%36!uQ38VS37!sU2!s~$!uK$2S38!s~$!s7%!s~'a!s~+9!xr%39!sT$!s~-9=S3:!sU2Q3!#h7&!uv+bO!$x1,!sc,cS3;!sH33!#ht/p+01c!sc+!s5'!sj'!t/,!sJ,!s_-d!s;-!xG+!$MO+!xG+[!xG&<O1S3=!xG0f!xG$Q32Q1[!t<,!$Gk&!x=/!s:'S3>!x@,Q!x;+!$HF+C!|Y+3?!x;6g!sn+@!x;&@!{P1!x6+g!sy/[!x6&A!x6'[!sy,h!sy+B!x6&B!x60Q!x1+!sP'Q3<!x13!$Cu/!s^';!sC3!s^+!tK+!$>A&S3C!s8,!x/5!$>h+!sb-k!s;-2~!#38%l!t:+!wq+!s>$m!wq3!s<,!wq,!s:0S3D!wq2!sE0Q!wf3!sD$!$4G&S3E!wf&E!wf5!sP0Q!w[3!sD$o!sn+F!w[&F!w[5!sP0!w[13p+020!w[:!sC1!w[0!sA$1!tK+G!s8,!w[0!sM0!sb02!w[24p+023!w[5!s>$4!w[3!s<,!w[,!s:2!wX0!sB0!wX4!sD$5!uC+HO2S3I!w[$H!w[5!sS0!w[4!sD$6!sq+J!w[&J!w[5!sP0!w[1!sA$7!w[:!sC1!w[0!sA$!%>5+!s5'!wX0!sJ2!s_-!%8D&S3K!s>$0Q2Fg01:IS3LO1Q2@Q3LO1g01;5S3MQ10f1O2S3Ng01;SS3OQ10!sE$<1S3Pg01<US3Q!s;'=@S3Rg01=_S3SQ3Sg01>?S3Tg01>_S3UQ!sQ&Q3RQ!sG$Q!sB$?CS3VQ10g01?nS3W!s1%@QS3X!tr$!$b04!%GR$3Y!s,%Z!s,%!uL$\Q!s[6!%De-]O1S3!s'$^O1!s$,S3_O2S3`O3g01A4S3ag01A[S3b!st$=O2S3cO4g01B>S3dO7g01B^S3eQ3SO1Q!uR9Q!uM$!t`92D!tK/fO2Q3aQ3cO4Q3dO7O8g01C@!s{,TO2S3gg01Cbf0f2g01DTg01DnS3hg01ENS3iO2Q12Q!s6%nf0f2O2Q3iO3dg01FZ!tR$Xf1O3O4S3ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB01!#JB%8!}d$[Q3_O2f0!{j&ff1!#Dj/7f0Q2:fYO1fTO2i287__arith!s}$8i292r2!s2$9i2:2q!s2%:i2;3H18!s3$;i2<3H17!s3$<i2=3H16!s3$=i2>3H15!s3$>i2?3H14!s3$?i2@2r1!s2$@i2A2q!s2%Ai2B3H13!s3$Bi2C3H1!tA%Ci2D3H1!sM%Di2E3H10!s3$Ei2F2H9!s2$Fi2G2r!s>%Gi2H2q!s2%Hi2I2H!t~%Ii2J2H!t}%Ji2K2H!t|%Ki2L2H!t{%Li2M2H!tz%Mi2N1r!s1$Ni2O1q!s1$Oi2P2H!tw%Pi2Q2H!tv%Qi2R2H!tu%Ri2S2H!tP%Si2T1H!s1$Ti2U7__sat4!t`%Ui2V!s7&!u=%Vi2W!s7%5!sd%Wi2X!s7&!t%%Xi2Y!s7&!tF%Yi2Z!s7&!tc%Z!x`%1dQ2:f6!#Iq$!%0p$!#6t$3p!#J1$!y1%Cf0Q19!s<,!%Os$!#S}%!ya%!sB-J!yh'!s]5Y!s]%O2S3k!s;$f1O1p+01Wf!sZ&5Q16p+01\f!t,6\!tI&S3l!sE%Cf2!sD2JO2S3m!tl'!st']f3!st5]!st+n!sE%Cf3!sD2!st$oO!#OJ$G9S3pf0!sy&^f4O2Q2uQ2vQ2yQ2zQ!#Mv'a!#7M'q!#:a&!s>'O2Q!#Mn4c!sV&!#Ox13r!#Mq+!$yD$f}O3S3s!#Mt5!si3S3t!#M@+!sC%fvO3S3u!#Mz5d!sc4v!sc,!#H&$fwO3S3wQ!#Mu4eO!#Mu0S3x!#HR1WO2S3yQ!#M`1!#H?,W!#H?1!#MV1!s:'S3z!#>r+S3{!#HB1!sH$|Q!#MO7g!sG+}O2S3~Q1CQ3}!u-14!#H@2WO2S41Q!#MH7h!sG+!ty$8Q42!#>~/S43!#H;1!sS$4!#MI5i!sD+5!#?/,S46!#HD1!sI$7!#MM5j!sD+8!s8,!sn,9!#HJ1!sP$:!sh0k!s>+;Q!#MY-!#HP&S4<Q!#MF1!#HS3!s<,!#MF1!s:,!tb,=!x&,!#Hr'4>Q!#M>7!#HV'4?O2S4@Q1CQ4?!zo14A!x&,!sV,BQ!#M<7!#H_'4C!x&&C!x&2D!x&,!sS,E!#MB4!#He6S4F!x#+!sF+S4G!#MH4!#Hk+4H!s8,!sn,I!t6,!sP,J!sh0!#Hq&S4KQ!#MQ,!#Ht'S4L!#MT1!#Hw4!s<,!#MT0!#Hw5S4M!#MT'!sE+S4N!#MW7!#H}+4OO2S4P!x#$O!x#2Q!#M]'!sV-R!#M`7!#I'+4S!x#&S!x#2T!#Mc'!sS-U!#Mf5!#I15S4V!#Mi+!sF'S4W!#Ml5!#Hk&S4X!s8,!sn,Y!t6,!sP,Z!sh0!#I@'4[Q!#Mu-:!s>+\!#Mx2;O!#Mx6;!x#1!s:0S4]!x&/^!#M~+!sH,_!#N%8!%Xl&S4`O2S4a!x&$`!x&2b!#N++!sV,c!#N/8!%VV&S4d!x&&d!x&2e!#N2+!sS,f!#N55>!x&7g!#N8+!sF'S4h!#N;5?!sD+i!s8,!sn,j!t6,!sP,k!sh0!%UP&S4lQ!%nu$-!#k;$!s%72AQ3Lg01GVS4mg01HBS4n!#M:$HkS4o!s1%ITS4p!sX$WO2S4qg01J=S4r!sD%JfS4sQ!s%4g01KES4tO1O1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO2O3S4{Q!tF$Q!tA$Q4qQ!t+$Q4yO2O3!s<4tO2S4|O3S4}O3O3g01KdS4~O2S5!uJ&Q4m!sx:sQ4zO1S51O2S5!t'$!sM8x!tG%!t-$Q!t%%3!t%&!s/,0Q2FQ3LO1O3!s$%!#RC,LPS54Q10Q!s+$g01LnS55Q10O1f2!s;%Q!#Rd$5O2S56f3Q!sE&O4O4f1Q!sd-!sU07O2S57f4!sU,f8!sG08O2S58f8!sv/S59!sL26O2S5:!sL/S5;!sQ%<Q!#T;%Q3P!#Q28P!#Su9MLS5=!sY9!#Q|E[O2S5>g01N0S5?!s<'XO2S5@!#Qs&6S5AQ!#RyH!#Se$!%n6%2S5BQ5?Q!#UY&NWS5C!vy$>!sP'<Q3]!sP%DO3S5E!s>,1DO1S5FO2S5GO3!#SN'S5H!tY,!v1;O:S5I!v1VW!u:-PO2S5JQ3\O3S5KQ3a!s?&2CO2S5L!t_&S5M!szA5Lg01O^S5N!t,&5KQ3`!uG,7!uDEPES5O!t18!u[XcQ3aQ!u7+!u4CQ!u/+3c!y4'AO2S5PO3S5Q!u}+RO7Q!w:^!t&+JO2S5SO3S5T!tv0S5U!tyWYO2S5VO3S5W!w8+!w:D!u?Y!#]s:!s%Y!%u]=<!s%=@!#^B-!#\{%5X!s;5!s$SS5!vg$Z!{m,3]O2S5[!wd+\g01PiS5]!vA7f:O6S5^!w?E!}UM^O2S5_!w<:!%xj,S5`O2S5aO3S5b!yh$B!{`+!tZd5[!tO'qO2S5cO3!t0$_!v4+d!t3`5GQ5?Q!#7-'S5e!zwDO!uA\J!uA'UO2!u>%!#cD'!ttBW!uk$J!#5$4!x{:;O6S5fO8!s$'S5g!s/%Q3gQ3jpB212!#_1$!#_C$6!#c'$i2[4__x!$,j$[i2\4__x3!s4$\i2]4__x4!s4$]i2^4__x5!s4$^i2_4__x!sl%_i2`4__x7!s4$`i2a4__x8!s4$ai2b4__p!#dC$bi2c4__p!t>%c!#C[A3<Q3p!#D`%5h!#E8$!#\x$32Q1[!#>^$if4O2S5j!#E2'5k!#\p'f3Q3[O2S5lf7!#\h$7Q19Q5lQ3_O!#]R+7Q18f2f8!sI%!s_$2!#_b4f2!#_Z$!sM2!#_R'!sO&5Y!#@g$mf;!#HP$19f9Q!|?%nf5!s:-1qO2f:O2S5o!uR&9Q1XO3S5p!%kK'f9!yR$!u5%!s7$7!tA$f9O2O2fA!uj%!s+;S5q!sA8127!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!&4R$!%Uw$cf0Q3p!tW$!%Zd/;!s%g!#7$<5XO1S5rO1!s$b2S5sf2fXQ1sp+02BO1!u>,f!$44%!s<%4!s0+3!s0&f7fSfWfZp+01Ep+01Ip+01M!#[5$B!|a$!#gn$!#gc$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!sh%C!s+$D!s+$E!s+$F!s+$G!s+$!#i/$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zi2d1V!}\$d!$9-$!#fS0^O!#fS%5t!&:@,!sD0JO2S5u!|$$!#f=-3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3{Q3|Q40Q41Q43Q44Q46Q47Q49Q!#_0$!#^v$4<Q4=Q4>Q4AQ4BQ4DQ4EQ4FQ4GQ4IQ!#ZY$!#ZG$4LQ4MQ4NQ4QQ4RQ4TQ4UQ4VQ4WQ4YQ!#V&$!#Up$4\Q4^Q4_Q4bQ4cQ4eQ4fQ4gQ4hQ4jQ!#QP$!#Q>,!#4d+!#MN%!#MF&!#LU&!#M6%!#Lk<2O2S5vf2!#Lk,!s2:S5wO4!#L7B!#B;V5Q!#F3S5T!#:/'S5x!#<#Y!tz:!#:w94O6S5yQ!#G2>5U!sc;5O6S5z!#<-F6O6S5{!#;wD!#;o$!#:k$!#:c$i2e4__p!#;{$e!y63!#94'!#IY$f1!|;%1!s9&!|3$|!#:$+f3!#p|&f!|o'}O2S5~!#:#-!|k&6!y\%61f4O2O2f6!#84?!#7h%!s+$e!#7n%CfX!}k+!#5E$YO2S6!#k2%!#5R+XO2fX!s6-SfWO!#wb$!#5J~!#5J~!#5J7!#5E+n20010!s#$211000!s'$i2f1o!sQ$fi2g3HWy!sX$gQ!$ME$Zf1O1O1S63ei2h2H!sD%hi2i1!s1%i!~]$kQ63!wj-i!y</!#j+%[!#^9&64!#x10!sD+3!sD$5O!xo$6!s<$!#x2&X!#x22]!#x2,3n!#wx+!#vp$!sP/^!#wf,5t!#wT+!#7m%!#w=,_!#w=<!%p`&S6!#cu'!s>'!#w=7!#um2!#@I%68!#w=+!#vX%~O3S69!#w=5!#vX36:!#vX1[fwO3S6;!#w=5e!sc4<!sc,!#vX$fxO3S6=!#w=+3z!sT,>!#r#+!#uw'6?!#w-2gO!#w-6!#uW&O2Q3}!#gk,6@!#qp+!#u{'6A!#vt/!#ui$CQ42!#v_06B!#q[+!#ui'6C!#v_8!#uI'6D!~S%6D!#gV06E!#q[+!sS,F!#uv+4:!#gG-6G!#vM+!#u]'6H!sU-!sD'k!#g5,6!#q:+!#u{+6!#q:/!#u{$!s>$!#q:'!s>$!#u/'6L!#v;2nO!#v;6!#tg&O2Q4?!w:/M!w:,!#u3'6!#q'04CO2S6O!w=$C!yL2P!w=,!#t|'6Q!#ur7!#t_+6R!w=&R!w=2S!w=+!sS-T!#k/+4J!w=0U!#uc+!#ts'6V!sU-K!sD&2!w=/!zH,!#u9+6X!w=/!#u9+6YQ!#uQ-!#tE'6Z!#uQ25O!#uQ65!w=-O!w=/[!#uB+!#tI'6\!w=1S!{Q&S!w:2]!#u,+!#t7'6^!#u,8!#sr'6_!w:&_!w:2`!#u,+!sS,a!vc-Z!w:0b!#tv+!#t-'6c!sU-[!sD&9!w:/d!v1,!#tL'6e!w:'!s>$!#tL'6fQ!#td-!#sU'6g!#td2<O!#td6<!w:-`!w:/h!#tR+!#sY'6i!w:1dO2S6j!w=$d!w=2k!#t@+!#sJ'6l!#t@8!#s,'6m!w=&m!w=2n!#t@+!sS,o!vf-k!w=0p!#t1+!#sA'6q!sU-l!#sG+!s\,r!v4,!#s_'6s!w='!s>$!&GY&S6t!#I_L!#Ie/2Q3N!#I3$!#I%\5MQ5y!#d|[5z!#I=GK!#^<&6u!#GA-!#F~W!#FvC!#@:$vf1O2!#?p%f4!#Fd,3!yq$S6w!#FAW!#Al+2C!x-&fX!#@F$!#FZ$!sD/3[O2!#[A%fX!s>,!#FN~!#FN~!#FNL!#Tm2_O!#J|%6x!#Tm5!sD$JO2S6yO!#Tm267Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6CQ6EQ6FQ6GQ6HQ6IQ!#=b$!#=P$6LQ6MQ6NQ6PQ6QQ6SQ6TQ6UQ6VQ6WQ!#9u$!#9c$6ZQ6[Q6\Q6]Q6^Q6`Q6aQ6bQ6cQ6dQ!#63$!#5y$6gQ6hQ6iQ6kQ6lQ6nQ6oQ6pQ6qQ6rQ!~F%!~4-!zb'!s%4!#{U+!#{g'!#{^+!~Y,!#yNC!#vNCQ!#SDE!#rW[5JQ5>!#jU%!#U4'!~H1!#gCG!~J-\!s+$]!s+$^!s+$_!s+$`!s+$a!~n0!w%A!#eu'5}!#ek+60O!#eA/4!~#%!#eA-4!#3/%O2Q!#c\x!#aR/CO!#aR6!s<$4!s0+3!#3F&!#aR$[p+01Fp+01Jp+01N!#FL$!#aR~!#aR~!#aR=!#3^+!#S-8!sL$f!sL$!#Rz&[!#Rz&ze!s>$h!s+$iQ10Q66Q6z!x3-iQ15!$LQ,!#4C&[O!#h:4>O1S6{!#f^&S6|O2S6}p+0!%i=$C!s0$!siA^O1S6~!si+70O!#m-0!sd><Q!tJ,O1S71O2S72!tLC3ZO1S73!t5P!tn&S74!s,%5O2S76!u^P_!si'7!s,%8!tOAJO2S79!t0AY!si364!sW7O!sW'70O2S7:!tE5O!u'-74O1S7;O2S7<!st@!uW0R!wL,=O2S7>!t3A1TO1S7?O2S7@!t33!#YK$!sb1M!se,O1S7A!sj$DO1S7BO!x_7!sH%6~O1S7CO2S7D!sz+2Q10!sN21_O1S7EO2O3!tE0!sD&<Q1QO1S7FO1S7G!t>>3YO1S7H!xG4MQ6}O1S7I!s`7I!#V;%!tm5MQ72!$|m$!s>46!s>%!t,'79O1S7J!t,7JQ2?!t,%!s$=!ty-!ys'!sq6!z7,!#8V'!zz:AO2S7K!si379O!u[9K!u[+!sr$7:!s`4<!t<17>!sH4@!t&67DO3!x^9RO1S7LO2O3!u}1!%%l1\!uH$p+01ZO5p+01U!uh6\O1Q6|O2S7M!sP%!td'Z!sJ1!#5/=!sE$1O2S7N!siA3!siA5O2S7O!siA!#3}33m!sW@!#3k4!~&+!%$8&!sf7O!um/S7P!si>!#3r$Q!slA=O2S7R!sl??O2S7S!sl@!zv9M!sH,O1S7TQ!#3Z&!sn27TQ!#3R$UO!z&3!sF+!#3J5TQ!#3:&!sv6!#3267MO1S7V!sX7V!#328Z!s]$N!#323!s>%O!#3203mO1S7W!t,7W!#32P!y=']!{h+Xp!~a$!s|'[!sJ1!{h>]!{h+Y!siA3!siA!{h$Z!siA!{h5o!sW@!{h>]!{h-!sf3O!um/S7[!si>!{h%\!slA!{h$]!sl?!{h$^!sl@!{hA]!{h%_!{h+!sn27_!{h&`O!zA3!sF+!{h6_!{h+!sv6!{h8XO1S7a!sX7a!{h9[!s]$Y!{h4!s>%Z!{h2oO1S7b!t,7b!{hD!#8s3!w7$]p+01\O5S7cf0!zX3^!|-+d!sM%!tB'\!sJ1!|-'g01QMS7e!sn$!sq%4p!#Ul$!t:$!sf+]Q1bO2O2S7f!#I\%!t[%!x5%gO2S7hQ15Q27Q1x!s%$7Q1vQ1xf0Q1zp!%4h$!v8'g01QgS7if0!t5%^!t5+^!v9$!s?$g01S@f0O!}a$j!t}%pB0121!wW%27Q22Q2!%?h+!%Mm'!t8,!uH$24!t6:!s?%Q25!t4'k!w<%!uU$_!vI&!%Bq$!tG/17g01TYS7lg01V6!wi,O2S7m!vU+Lg01WUS7n!vF+!%CT25!w90`!$r8/bO2S7o!sX%!u]:a!z%-!uA%!$#W+!uA%S7p!u1,O!si%!uS%!uh$1!z{,^Q1M!%Ch$O2O2i2j2a'!s_$!w?&O2S7qg01XlS7rQ7fQ7g!$1_~!$1_~!$1_9Q1!s%=!$YS2!$X{$vO2S7sQ!$\%&YGS7t!s1%Z0S7u!s1&QS7v!$T;&7w!$Z-,t!s9%xO3S7yQ4|O3S7z!$Ym&7{!tC:sQ5!}$$!~B$}!sB&52!sK1uO2S7~!s:&7x!t'%80O3S81!$Zy'!#^+-S82!#ib8!#ih/9!$4C/9O2S83!$Yg0!$[&'5:!$ZI-!$Zx46f9!$4o,3!s='7!s=/O4O4S84!$Z5XQ!$Y#Kc!$Xo'Q!$Xj13^O2S85O3S86Q!$XR08!#kz[\Q5fO7S88!$Ll`!$NB$QO2S89Q3ag01ZoQ!$Rc+\O2g01[RQ!#5c$S8:!#ls&8;!$M$`WQ3aQ89!su+<!suab!$LV/S8=!vvD!$O8C!$NcD!$NLOdO2S8!#e8%!ve-?!#fQ|!$_h+!#3=$8@!tZ&6|O2S8A!#fl%B!$<zHB!$Z4+!so+70O2S8B!$^CL!t2A8@!|R$!$Qd+!#hH&!$^\\!uS'S8C!uVG!w_+!}T%D!$R:+!s$'!#itji2k4__x9!s4$k!s+$b!#95A!$QE'!#}M+f9O2f5!#}<,8E!#=`%5Yf6!$OQ%8FQ18f9!#>K$8G!#Co$f3!$O:$!sG$H!s:&:!$PB$8If4O2S8J!s=+1qO2f;O2S8K!tR&!$18$S8L!sJ,!''=&S8M!#D~'f:!z+$f9!#?8$9!s9%!#Mm+!sr$;f9!#?h&f:!$Qy$Cf;!#DX%!uO'N!#l-7!s+G!#lRTk!#lX$f0Q5sf!%`3%!$@:$!$O'B3!s0&p+02@!#lf%!$O0$Zf|p+01Ap!$O34RfSp+02>ODS8!#k1$!#li~!#li~!#li7f5p+01]!#Co~!#Co~!#Co@!$'i9vf1!$Md,8P!$Mbv!$jA'8AO3S8Q!#5G1R!#7wL3cQ8BO3S8S!sd+T!#6~-!$MjO!#6hH!$n0'O7Q5yO7S8U!$+uO!$+c6!#:v$Vf1O2S8W!$La,!#:F$XO2S8YO!#Tg+f1f2O2Q5~O2f3O2S8Z!$+s:!#S$3!~L%JO2S8[!~J$!#Oy&2@Q6!#Pr$!~`%!sS'fSO4S8\!uF$!~<~!~<~!~<:O2O4O3i2l1R!wa$l!$+j$!#^'3^!#^n&8!#Vx%!#VQ:!#^n<^!#^n&8^!siA!#^n35u!sW@!#^n=^!#^n,!sf3!sG+!yv%_!si>7;O2S8`!slA=O2S8a!sl??O2S8b!sl@!#^n@^O1O1S8c!#^n'!sn28c!#^n$8dO!#]G2!sF+!#^n48c!#^n'!sv6!#^n7dO1S8e!sX7e!#^n8\Q1MQ8]!#^n3!s>%^!#^n05uO1S8f!t,7f!#^nE!z84_!z{+gp!#]f2!sJ03!siA!z{$h!siA!z{46y!sW@!z{>_!z{-!sf3!sG+!z{%i!si>!z{%j!slA!z{$k!sl?!z{$l!sl@!z{A_!z{%m!z{+!sn28m!z{&nO!yT3!sF+!z{6m!z{+!sv6!z{7!wE06|O2O1S8o!sg7o!{29]!zr$g!{24!s>%h!{216yO1S8p!t,7p!{2B!#fx3`p!#bq+5S8q!#fx4`!{P+r!sM%!t@'^!sJ2!{P'!#fs4a!#dT$_!sa+_!#fs&8s!#ao%!tV%!x=%t!v;%!#fp<!'Kk-!#fk+`!t,+`Q!#fVPb!#fV:!sy0!#fC-a!ul&!#fC6Q7lQ!#f,$!ug$LQ!#f$$_!#f$Db!#f$%!#evA!'K`$!#eY:a!#eY2`!#eY/!sY$!#eS'Q7rQ8sQ8t!$_+8!%V$&S8u!tt$X!s>,!$_+7!$]\2!#Ni&v!$_++!$^G$p+01@O3S8w!$_/5!$^J38x!$^J1[fxO3S8y!sc,3>!sT,z!sT,!$^J$fyO3S8{Q2}Q3~!sL'|!$Z\+!$]s'8}!$^p2hO!$^p6!$]h&O2Q42!#Ss-~!$Z\+!$^4'90!$^p/6DO2S91Q1CQ6D!$^s092!$Z\+!$]}'93!$^s/48O!%G9$8!$Qw094!$^a+!$^2'95!$^2+6!$ZJ/9!%V0,!$^''9!%V0,6!$ZJ%1lO!$Qw+98!uz,!$^I'99!vM$!%Tq/!s>$:Q!$^a-!$]d'9;!$^a2oO!$^a6!$]V&O2Q4C!w'-9<!w',!$]z'9=!$V6/6RO2S9>!w'$R!yc19?!w'+!$]k+9@!$V6/4H!w'&H!w'2A!$^O+!$]x'9B!$UM+6X!w'0C!$^O+!$]q'9D!sU-Y!sD&3!w'/E!$^O+!$^7'9F!w'/!$^7+9GQ!$^O-!$]R'9H!$^O26O!$^O66!w'-S!w'/I!$^O+!$]k'9J!w'1_O2S9K!w'$_!w'2L!$^R+!$]\'9M!w'1X!w'&X!w'2N!$^@+!$]i'9O!vT-e!w'0P!$^@+!$]b'9Q!sU-f!sD&:!w'/R!uz,!$^$'9S!w''!s>$!$^$'9TQ!$^@-!$]C'9U!$^@2=O!$^@6=!w'-d!w'/V!$^@+!$]Y'9W!w'1mO2!w$$m!w$2X!$^=+!$]G'9Y!w$1i!w$&i!w$2Z!$^'+!$]T'9[!vQ-s!w$0\!$^'+!$]M'9]!sU-t!sD&A!w$/^!uw,!$]k'9_!w$'!#^G&!s>&`!#v'D!#sQ,!#qsD!#pVD!#p7D!#o8D!#ncD!#n6~!#n6+!#mK~!#lJ+1O2S9a!#m;e3O2S9b!#m;6!#k#~!s+$!#jwH8EQ8FQ8GQ8HQ8JQ8KQ8LQ!#i;071!#i;4!#G$&!#hi~!#hiHDO!#hi&!s0$!#hi3!s<$3!s0&!}@$!}H&DO1f7f\f~p!&_H&Gp!&M[&Op+01T!#hi$@O!#\Z$!#hf~!#hf~!#hf87p+01_!#G2/8uQ8vQ8wQ8xQ8yQ8zQ8{Q8|Q8}Q8~Q90Q92Q93Q94Q95Q96Q97Q98Q!#AJ$!#A8$9;Q9<Q9=Q9?Q9@Q9AQ9BQ9CQ9DQ9EQ!#=o$!#=]$9HQ9IQ9JQ9LQ9MQ9NQ9OQ9PQ9QQ9RQ!#:<$!#:&$9UQ9VQ9WQ9XQ9YQ9ZQ9[Q9\Q9]Q9^Q!#6d$!#6R1!#hf2!#hQ~3cQ9aO3S9!#vr19d!#hQO!#3&9!#g>d!#4y$ef!s,$f!#g>-!}y+!#fxM!|[$JO2S9g!#:s$!#PC%2B!sJ2!#Z6%!sA&!s>'fSO!u:%!#g+~!#g+~!#g+=!wJ$!#g#:`!#^?&9hp!#VX?!$[m<`!wA+i!si@!#^Q=`!#?j%!sf7!sG+70O2S9j!si>7;O2S9k!slA=O2S9l!sl??O2S9m!sl@!#^Q@`O1O1S9n!#^Q'!sn29n!#^Q$9o!sj+2!$<Z+!sF%!#^Q49n!#^Q'!sv6!#^Q?`!#^Q+9p!sg7p!#^Q8^Q1MQ8r!#^Q3!s>$9!#^Q19iO1S9q!t,7q!#^QC!yl4a!zW+rp!#]N2!sJ08!si@!zW%s!si@!zW>a!zW-!sf3!sG+!zW%t!si>!zW%u!slA!zW$v!sl?!zW$w!sl@!zWAa!zW%x!zW+!sn29x!zW&yO!xy3!sF+!zW6x!zW+!sv6!zW@a!zW-z!sg7z!zW9_!sl471O!$c'4!sM$9r!zf2sO1S9{!t<7{!zf@!#f73bp!#be+5S9|!#f74b!{++}!sM%!t>'`!sJ2!{+'!#f74c!#d5$a!sa+a!#f7&9~!#bM%!tV%!xJ$:!%C7%!#f7<d!#f77b!t,+b!#f7Qd!#f7:!sy0!#f7-c!ul&!#f7@!ug$!#f7&a!#f7Dd!#f7He!#f7?c!#f72b!#f7A9~Q:0!#f78!#dq&S:1!tt$X!s>,!#f77!&[<&!#f71:2!#f7+!&\Z$p+01BO3S:!&eM6!sl3S:4!#ea+!sC%fzO3S:5!#f7,B!sT,6!sT,!#dl$f{O3S:7Q2}Q91!sL'8!#b2+!#dS':9!#f72jO!#f7,4:O2Q48!#Yq,::!#a{+!#d]':;!%Er0;O2S:<Q1CQ4;!#f$0:=!#f$+!#dm':>!#f$/6KO!%8y$K!#Yt0:?!#f$+!#ds':@!&=D5!#dy':A!#Z--:B!#f:+!sI,C!&=D5n!sD+D!s8,!sn,E!%D~1!sP$!#bG/!#e7$!s>$!#bG'Op!#dh-:H!#fL1!#dG$!#^B&4JO2Q4H!w@/I!w@+!#dr+:!#b804KO2S:K!w@$K!yi2L!#f=+!#e&':!#b806Y!w@&Y!w@2N!#f=+!#e0':O!&2U0!sD$!&[b'!w=/P!#fL+!#eV':Q!&2U0!sD$!#e\':R!s8,!sn,S!t6,!sP,T!sh0!#eI':UQ!#f^-!#dz':V!#f^28!w=0ZO2Q4X!w=/W!#fO+!#e+':X!w=1!s:$Y!w=$[!w=2Z!#fO+!#e<':[!w=1f!w=&f!w=2\!#fO+!#eB':]!w=1!sD$;!w=7^!#f^+!#eh':_!w=1!sD$!#en':`!s8,!sn,a!t6,!sP,b!sh0!#e[':cQ!#fp-!#e7':d!#fp2?!w=0kO2Q4i!w=/e!#fa+!#eA':f!w=1lO2!w:$l!w:2g!#fa+!#eN':h!w:1t!w:&t!w:2i!#fa+!#eT':j!w:1!#eZ/!w:0k!#fp+!#ez':l!w:1!sD$!%@=&S:m!s8,!sn,n!t6,!sP,o!sh0!+c`&S:p!#g&~!#g&~!#g&~!#g&~!#g&U5O2S:q!#g&e8O2S:r!#g&~!#g&~!#g&%5!#g&4!#Gs&!#g&~!#g&HFO!#g&&!s0$!#g&3!s<$3!s0&!}@$!}H&FO1f7f^p!$Pk9Qp+01V!#g,$B!#g,~!#g,~!#g,?9p+01a!#H$/:1Q:2Q:3Q:4Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:=Q:>Q:?Q:@Q:BQ:CQ:EQ!#B'$!#Aq$:HQ:IQ:JQ:LQ:MQ:NQ:OQ:PQ:QQ:SQ!#>>$!#>+$:VQ:WQ:XQ:ZQ:[Q:\Q:]Q:^Q:_Q:aQ!#:Q$!#:?$:dQ:eQ:fQ:gQ:hQ:iQ:jQ:kQ:lQ:nQ!#6g$!#6U1!#g,~!#g,5:qO3S:s!#g,0:t!#g,O!#3,9!#g,e5O2S:uf1O2S:v!#g,-!}|+!#g,M!|^$J!#f]$D!#Q6&2D!sG2!#g&,D!s>,!#g&~!#g&~!#g&cb!vS&S:wp!#WK>!#^f=!%qa&!sf7!sG+70O2S:x!si>7;O2S:y!slA=O2S:z!sl??O2S:{!sl@!#^f@!+^f$:|!#^f'!sn2:|!#^f$:}O!#]02!sF+!#^f4:|!#^f'!sv6!#^f?b!#^f+:~!sg7~!#^f8`!sl4!#^f7!sM$9}!#^f0:wO1S;0!t<6;0!#^fA!yy4c!yy';!#]c4!sJ0!yy=c!yy-!sf3!sG+!yy$;!si?!yy$;3!slA=O2S;4!sl??O2S;5!sl@!yyAc!yy$;6!yy+!sn2;6!yy%;7O!xC3!sF+!yy5;6!yy+!sv6!yy@c!yy,;8!sg78!yy9a!sl4!yy8!sM65!sM'!tZ';!v1$9!tK79!z0>!#en3dp!#bD+5S;:!#en4d!zN+;p!#c11!sJ1!zN'!#en4e!#cl$c!sa+c!#en&;<!#b+%!tV%!xW%!yi$>Q!#eq?f!#eq7d!t0+d!#eq3S;?Q!#et?f!#et:!s|0!#et-e!ur&!#et-S;@O2S;A!yP&!#ez'!us$!#ez&c!#ezDf!#ezHg!#ez?e!#ez2d!#ez9S;BO2S;!|T$DQ7rQ;<Q;=!#f'8!'B;';E!t}$X!s>,!#f'7!'@f&!#f'1;F!#f'+!'Ai$p+01DO3S;G!#f'5!sl3S;H!#eU+!sC%f|O3S;I!#f',C!sT,J!sT,!#do$f}O3S;KQ2}Q:<!sL'L!#f'+!#dV';M!#f'2lO!#f',99O2Q6K!#Y;,;N!#f'+!#d`';O!#f'/9:O2S;PQ1CQ9:!#f'0;Q!#f'+!#d^';R!#f'/:!&+h%:!&+h1;!&$Q+!#dR+;T!#f'5!#dX';U!#YA-;V!#f'+!sI,W!#f'4!#e%$!sD$X!s8,!sn,Y!#al+!sP,Z!sh01!s>+!&rG'!s>$!#dV';\!#f'23!w@,[Q9FO2Q6Y!w@/]!#f'+!#d`';^!#]U/9GO2S;_!w@$G!yi2`!#f'+!#da';a!#]X/:!&+k%:!&+k1;b!#f'+!#dU';c!#f'5!'A+'!w=/d!#f'+!#d{';e!#f'5!#e%';f!s8,!sn,g!t6,!sP,h!sh0!#d}';iQ!#f'-!#dV';j!#f'2:!w=0SO2Q6f!w=/k!#f'+!#d`';l!w=1TO2S;m!w=$T!w=2n!#f'+!#da';o!w=1`!w=&`!w=2p!#f'+!#dU';q!#f'5=!w=7r!#f'+!#d{';s!#f'5!#e%';t!s8,!sn,u!t6,!sP,v!sh0!#d}';wQ!#f'-!#dY';x!#f'2A!w=0_O2Q6t!w=/y!#f'+!#dc';z!w=1!#Ef$Q9!&z?1;{!#f'+!#da';|!w:1!&+k%:!&+k1;}!#f'+!#dU';~!#f'5D!w:6<!'I?,!#d{'<1!#f'5!,GG&S<2!s8,!sn,3!t6,!sP,4!sh0F!s>+5Q!%E4I!%Cx=7|O1S<6O2S<7!%C[&}Q!%CQ9!#fw~!#fw~!#fw~!#fwJ=!#Zwq8@Q5P!#g'^5SO3S<8!%:z+6!#i3v<8!tp^V!#hjJ!#hl~!#hl^1A!#hl31JO!#Jq$!&gx&!sV,;!&fV$:!sV%:!s9&!#Rq'2Q10f<f:!#JB&f;f<!sQ%<!%;]/!s+b!#iqiHO!#iq&!s0$!#iq3!s<$3!s0&p+02F!#56%HO1f7f`p!$Qs9Sp+01Xp+02A!#iv$DO!#_I$!#iv~!#iv~!#iv8;p+01c!#Ks/;EQ;FQ;GQ;HQ;IQ;JQ;KQ;LQ;MQ;NQ;OQ;QQ;RQ;SQ;TQ;VQ;WQ;YQ!#Ev$!#Ed$;\Q;]Q;^Q;`Q;aQ;bQ;cQ;dQ;eQ;gQ!#B1$!#Aw$;jQ;kQ;lQ;nQ;oQ;pQ;qQ;rQ;sQ;uQ!#>D$!#>2$;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<3Q!#:Z$!#:H1!#iv~!#iv+!'#I%!#ih'<9!%9yG!'#0+S<:!#3{'!%;4:yQ<:O7S<;!#j#^5|f1O2S<<!#iu,1YO2S<=!~X%5f!~Q$61Q!&_z,!'Rz+<>!}s:!#j@,!|x0O!#UR%2F!#X='!}F%!&sq%!sA&!s>'!#j8~!#j8~!#j8^Op!&Zm,p!#[j5!sG+70O2S<?O!#ad8d!#bR&<@!slA=O2S<A!sl??O2S<B!sl@!#bR@dO1O1S<C!#bR'!sn2<C!#bR$<!&,<4!sF+!#bR4<C!#bR'!sv6!#bR?d!#bR+<E!sg7E!#bR8b!sl4!#bR7!sM6!#bR4;O1S<F!tK7F!#bR?!wj4e!yC-!#aL/!sG/!%y28!sE,;!sfC!y=$G!si?!y=$H!sl@!y=A!,F|$<I!y=+!sn2<I!y=&JO!w_3!sF+!y=6I!y=+!sv6!y=@e!y=-K!sg7K!y=9c!sl4!y=8!sM6!y=4!sE01J!tZ%L!tZ7L!yL<!#hv3fp!#eF+5S<M!#hv/!wQ$f!yj-!#f0-!sG0!%vn,\0S<N!sk$!sn%!#cJ&!u0%!sf'e!#D]%!#e#%!tU%!xc%OO2S<PQ!#hu?h!#hu7f!t,+f!#hu4<QQ!#hu?h!#hu:!s|0!#hu-g!ut&!#hu/<RO2S<S!y\&!#hu'!up$!#hu&e!#huDh!#huHi!#hu?g!#hu2f!#hu:<TO2S<UO2S<VQ<NQ<QQ<UQ7eQ<SQ<Tg01\JS<WQ22Q<R!+9b%EO!+9b&!,L4%EO1O3S<XQ7r!+:3%<X!#jl-S<Y!v}/Q<XO1S<Zp!y-39Q<ZQ25!sF$!zt&!y&%[fA!t&$!vE%!tI'!sf6!te4!sl$S<\Q<O!#kB8!#i|&S<]!t'$X!s>,!#kB7!++'&!#kB1<^!#kB+!++c$p+01FO3S<_!#kB5!sl3S<`!#jl+!sC%f~O3S<a!&qa5l!sc4b!sc,!#j=$p!%:}%<cQ2}Q;P!sO'd!&mH1WO2S<e!#kT2!&mH,WQ:FO2Q:!+,i,S<f!&m91!sl$g!#kT/:GO2S<hQ1CQ:G!#kT0<i!&m91!se$j!#kT/;!%1Q%;!%1Q1<k!&m#1!sb$l!#kT4!#j%+<m!#^j/n!&m91!sI$o!#kT52!sD+p!s8,!sn,q!t9,!sP,r!sh03!s>+sQ!#kT-!#j#'<t!#kT2!&mK/:TO2Q:R!w@/u!#kT+!#j1'<v!#b~/:!~&$w!w@$U!y>2x!#kT+!#j2'<y!#c%/;!$NB%;!$NB1<z!w@,!#i~'<{!#kT5!-Cn/!sd'|!w=,!#jL'<}!#kT5!#jR'<~!s8,!sn+=!t6-!sP+=1!sh0!#jN'=2Q!#kT-!#j#'=3!#kT2!&mN/:bO2Q:!&m?-=4!#kT+!#j1'=5!w=1cO2S=6!w=$c!w=1=7!#kT+!#j2'=8!w=1!$NE%;!$NE1=9!#kT+!#i~'=:!#kT5?!w=6=;!#kT+!#jL'=<!#kT5!#jR'==!s8,!sn,>!t6,!sP,?!sh0!#jN'=@Q!#kT-!#j&'=A!#kT2C!w=0oO2Q:m!w=/B!#kT+!#j4'=C!w=1pO2!w:$p!w:2D!#kT+!#j2'=E!w:0<2!w:%<!'ud1=F!#kT+!#i~'=G!#kT5F!w:7H!#kT+!#jL'=I!#kT5G!sD+J!s8,!sn,K!t6,!sP,L!sh0!-1t&S=M!#kTA!#kH2!'e737xO3S=NQ4}O3S=O!#kF3S=P!&/oE!'b2&58f7!&/e86!&/~11!&0I/4O2S=Qf3Q!'bZ%=R!&/K~1!&#x']O2S=S!&/V+86Q5[!&/=-=T!#hnB!t5@8>Q3aQ8!'S5'=U!#iev!'XS$!'U:+=VQ5^O7S=W!u3`!v1&9Q5aO3S=XQ3aQ=!%qN'=Y!t'f5_Q!'WI&!&0P+=Z!t$`5[!'WI0=[!w:w!$K''5>O3S=\!#a,0=]Q8TO7S=^!#`[+!%tR^!%us+@!#n\,S=_!#nN}!#nH?!&+0'4Q19Q5i!&+%/=`Q18Q1df3O2S=aQ17Q5mf:O2S=bQ18Q5nf6O2S=cQ5oQ5p!#7|&9f6Q1[!'T]&!'Vl$f6!#^%$=!%lt%7Q18f7!&p%/7!'T|$O2S=e!tO%!s+J!#n2T!#n++sp+02JO!#mz14!s<'2:fh!#c}$!+%k&JO1f7fafbp!$X]/UfSO@S=!+@r$!#mc~!#mc~!#mc8<p+01e!#N</<]Q<^Q<_Q<`Q<aQ<bQ<cQ<dQ<eQ<fQ<gQ<iQ<jQ<kQ<lQ<nQ<oQ<qQ!#H,$!#Gs$<tQ<uQ<vQ<xQ<yQ<zQ<{Q<|Q<}Q=0Q!#D@$!#D-$=3Q=4Q=5Q=7Q=8Q=9Q=:Q=;Q=<Q=>Q!#@S$!#@A$=AQ=BQ=CQ=DQ=EQ=FQ=GQ=HQ=IQ=KQ!#<i$=M!{b,!#m`T!~eE=]!~eP3\!~e+S=gO7S=h!~\I!u<'!}$'!'vm%=if1O2S=jQ!&#}$!sE'!#?M&kf2O2Q6wO2S=l!|O5f0!{Q3SO3S=m!tN$!#l-~!#l-~!#l-;Q<[eO4O4!'~&$!#l:?f!#e5,!#_1<=O2S=!%s0+!si6?O2S=o!sl@!#e5@!,~c$=p!#e5'!sn2=p!#e5$=qO!#cW2!sF+!#e54=p!#e5'!sv6!#e5?f!#e5+=r!sg7r!#e58d!sl4!#e57!sM6!#e5<fO!#e5'=s!tZ7s!#e5=!ww4g!xb-!#]=;7=!sfA?!sfB!x\Ag!x\%t!x\+!sn2=t!x\&u!v~4!sF+!x\6t!x\+!sv6!x\@g!x\-v!sg7v!x\9e!sl4!x\8!sM6!x\=g!x\-w!tZ7w!x\:!#ji3hp!#g:+5S=x!#ji4h!xz-!#g|-!sG1!xz'!#jd4i!#ct$g!sa+g!#jd0!tP%!x\%y!vZ%!#ja<j!#ja7h!t&+h!#ja4=zQ!#ja?j!#ja:!s|0!#ja-i!ul&!#ja/={O2S=|!yR&!#ja'!um$!#ja&g!#jaDj!#jaHk!#ja?i!#ja2h!#ja:=}O2S=~!x#%=zQ=~Q7eQ=|Q=}Q!#jY$={!#jY%GO!#jY&i!#DL$GO1O3S>0!#jY+>!#lP0!vr-Q>0O1S>!xx59Q>1Q25!sF$O2S>!y\%=yO2S>3fC!#jY2!yc79!te5!sl'!#jV8!#i8&S>4!t$$X!s>,!#jV7!+M/+!#HL-S>5!#jV+!#iN$p+01HO3S>6!$V5,D!#Z;'>7!#ib+m!sW+AO3S>8Q2|Q4@!sO'9!sO,!#ht$p!%>y%>:Q2}Q<h!sO';!#j3+!#h^'><!#j31!#h=$!#j3&;ZO2Q;!%55->!+OL+!#hh+>>!#j3/;!vN$?Q1CQ;[!#j30>@!#eq+!#hf'>A!#j3/<pO!#]F$p!#]F0>B!#eq+!#hZ'>C!#j35!#h`&!#]F->D!#eq+!#i$'>E!#j054!sD+F!s8,!sn,G!t6,!sP,H!sh05!s>+IQ!#j0-!#h['>J!#j027!w=,[Q;hO2Q;!$RG->K!w=,!#he'>L!#aZ/;iO2S>M!w=$i!#a]0>N!w=,!#hf'>O!#a]0~!w=&~!w=2P!w=,!#hZ'>Q!#j05!#h`&!w=0R!w=,!#i$'>S!#j05!#i-'>T!s8,!sn,U!t6,!sP,V!sh0!#i&'>WQ!#j0-!#h['>X!#j02>!w=0vO2Q;!$RG->Y!#j0+!#he'>Z!w=1wO2!w:$w!w:2[!#j,+!#hc'>\!w:0==!w:%==!w:2]!#j,+!#hW'>^!#j,5A!w:7_!#j,+!#h}'>`!#j,5!#i''>a!s8,!sn,b!t6,!sP,c!sh0!#i#'>dQ!#j,-!#h['>e!#j,2E!w:/<4O2Q<2!w:/f!#j,+!#he'>g!w:0<5!w:%<5!w:2h!#j,+!#hc'>i!w:1!+xk%=!+xk0S>j!#j,+!#hW'>k!#j,5H!w:7l!#j,+!#h}'>m!#j,5!-r<&S>n!s8,!sn,o!t6,!sP,p!sh0J!s>+q!#j,A!#iC,!#h1D!#fzD!#fMD!#eYD!#dvD!#d>D!#ci~!+EO'7;O2O3S>r!$RzY!so,=O2S>sO3S>t!#cR+>u!u:+!#c]~!#c]@=`Q=aQ=bQ!#bz67;O2S>v!#b}2!uD$w!#Ak$!#b_~!#b_5LO!#b_6L!#CR$j!#b_$J!#8[%LO1f7fcfdp!$QK/WfSO!#Yh$!#b\~!#b\~!#b\8>!#F_$!#FB->4Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q><Q>=Q>>Q>@Q>AQ>BQ>CQ>DQ>EQ>GQ!#@Y$!#@G$>JQ>KQ>LQ>NQ>OQ>PQ>QQ>RQ>SQ>UQ!#<l$!#<Z$>XQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q>bQ!#9&$!#8p$>eQ>fQ>gQ>hQ>iQ>jQ>kQ>lQ>mQ>oQ!#5@$>q!za,!#b\T!|h/!#a][!{c%x!+0P1!{c%!%jW$!#aO<!zA/SO!+}2$!#aL~!#aL~!#aL<>3!#aLJh!#[$,!#Ul;!#[$@hO1O1S>z!#[$'!sn2>z!#[$$>{O!#YJ2!sF+!#[$4>z!#[$'!sv6!#[$?h!#[$+>|!sg7|!#[$8f!sl4!#[$7!sM6!#[$<hO!#[$'>}!tZ7}!#[$;!wr4i!wr-!#S@;!wrA!-^U$>~!wr+!#Ts2~!wr$!v94!sC+!wo6~!wo+!ss6!wo@i!wo,?0!sg6?0!wo9g!sl4!wo8!sM6!wo=i!wo,?!#WB6?1!wo8!#_o3jp!#\H+5!#_l4j!x2-!#]/-!sG0!x2+!#_l4k!#Y/$i!sa+i!#_l0!tM%!xT$?!vU&!#_l<l!#_l7j!t&+j!#_l4?3Q!#_l?l!#_l:!s|0!#_l-k!ul&!#_l/?4O2S?!'gd&!#_l'!um$!#_l&i!#_lDl!#_lHm!#_l?k!#_l2j!#_l:?6O2S?7!x#%?3Q?7Q7eQ?5Q?6!#_l%?4!#_l%IO!#_l&!-c_%IO1O3S?8!#_l+?8!#a[/!vr-Q?8O1S?9p!xx39Q?9Q25!sF$!yY&?!tg$:fE!#_i2!y`79!tb5!sl'!#_i8!+6r'?;!t$$X!s>,!#_i7!&W6+!#EV-S?<!#_i+!&X2$p+01JO3S?=!#_i,F!#Ow'?>!#_@+o!sW+CO3S??Q2|Q9!$fP%S?@!sO+!#^R%p!%8_%?AQ2}Q>?!sO'B!#[R+!#^<'?C!#_i22O!#_i,<rO2Q<p!#S#,?D!#[R+!#^F'?E!#_i/<sO2S?FQ1CQ<s!#_i0?G!#[R+!#^G'?H!#_i/>!,QL%>!,QL0S?I!#[R+!#^;'?J!#_i5!#^A&!#S&-?K!#[R+!#^a'?L!#_i56!sD+M!s8,!sn,N!t6,!sP,O!sh07!s>+PQ!#_i-!#^<'?Q!#_i29!w=,[Q=1O2Q<~!w=/R!w=,!#^F'?S!#W>/=!{o$TQ1CQ=2!#WA0?U!w=,!#^G'?V!#WA/>T!w=&T!w=2W!w=,!#^;'?X!#_i5!/]W/!sd'Y!w=,!#^a'?Z!#_i5!#^g'?[!s8,!sn,\!t6,!sP,]!sh0!#^c'?^Q!#_i-!#^?'?_!#_i2@!w=0?O2Q==!w=/`!#_i+!#^I'?a!w=1!,^k%=!,^k0S?b!#_i+!#^G'?!,-K0>a!w:&a!w:2d!#_i+!#^;'?e!#_i5C!w:7f!#_i+!#^a'?g!#_i5!#^g'?h!s8,!sn,i!t6,!sP,j!sh0!#^c'?kQ!#_i-!#^?'?l!#_i2G!w:0LO2Q=J!w:/m!#_i+!#^I'?n!w:1M!w:&M!w:2o!#_i+!#^G'?p!w:1n!w:&n!w:2q!#_i+!#^;'?r!#_i5!#^A'?!&^@/?t!#_l+!sI,u!#_l5!/Q8&S?v!s8,!sn,w!t9,!sP,x!sh0L!s>+y!#_l~!#_l~!#_l~!#_lj?O2O3S?z!#_l0=gO7S?{!#_%~!#_%g?O2S?|!#_%1!#HI'!#^~~!#^~6NO!#^~6!-&&%l!#^~$L!#7p%NO1f7feffp!$BZ'p+01Y!#^~~!#^~~!#^~A@!#Et$!#EW-?;Q?<Q?=Q?>Q??Q?@Q?AQ?BQ?CQ?DQ?EQ?GQ?HQ?IQ?JQ?KQ?LQ?NQ!#?n$!#?\$?QQ?RQ?SQ?UQ?VQ?WQ?XQ?YQ?ZQ?\Q!#<%$!#;o$?_Q?`Q?aQ?bQ?cQ?dQ?eQ?fQ?gQ?iQ!#8?$!#8,$?lQ?mQ?nQ?oQ?pQ?qQ?rQ?tQ?uQ?wQ!#4R$?y!z^,!#^~T!|e/!#^~\!{`$}!#^~+6vO2S?~!#^w?!z:/!#^w~!#^w~!#^wD?:!#^wE!#YC&!/2^$@0!#YC'!#U#1@0!#YC8!sC+!#YC4@0!#YC'!ss6!#YC?j!#YC+@1!sg71!#YC8h!sl4!#YC7!sM6!#YC<jO!#YC'@!uC82!#YC9!w,7k!w,%3!w,+!#Qi1@3!w,9!sC+!w,63!w,+!ss6!w,@k!w,-4!sg74!w,9i!sl4!w,8!sM6!w,=k!w,-5!tZ75!w,6!#]H3lp!#Y|+!#]H0!wH'l!wH%!%p:+!#Zk-19Q@6!wH+g01\dS@7!t11m!sl$!#XI%KO!#XI&m!#:|$KO1O3S@!#^d,!#VU'@9!+@N25!07r,S@:!u2$fG!#WD8!'-X'@!#WD0o!#WD8!&Gq'!#WD1@!#WD+!&I&%p+01LO3S@!#WD-G!#GR'@!#WD+!sz&p+01EO3S@?Q2|Q:K!sO'!#WD,!#V,$p!$|a%@AQ2}Q?F!sO'!#WD,!#Uo'@!#WD3!,[r,WQ>HO2Q>F!#JZ,@!#WD,!#Uy'@!#WD0>IO2S@FQ1CQ>I!#WD0@!#WD,!#Uz'@!#WD0?MO2Q18Q?M!#J]0@!#WD,!#Un'@!#WD6!#Ut&!#JZ-@!#WD,!#V<'@!#WD68!sD+M!s8,!sn,!#WD,!sP,!#WD09!s>+!#WD0!#Uo'@!#WD3!,[0/>VO2Q>T!w=/!#WD,!#Uy'@!#WD0>!t@$T!w=$W!#Nt0@!#WD,!#Uz'@!#WD0?[!w=&[!w=2!#WD,!#Un'@!#WD6!,ZC6@!#WD,!#V<'@!#WD6!#VB'@[!s8,!sn,!#WD,!sP,!#WD0!#V>'@!#WD0!#Ur'@!#WD3B!w=0cO2Q>a!w=/!#WD,!#U|'@!#WD0>!$R}$Q>!+iO1@!#WD,!#Uz'@!#WD0?h!w:&h!w:2!#WD,!#Un'@!#WD6E!w:7!#WD,!#V<'@!#WD6!#VB'@h!s8,!sn,!#WD,!sP,!#WD0!#V>'@!#WD0!#Ur'@!#WD3I!w:0pO2Q>n!w:/!#WD,!#U|'@!#WD0>q!w:&q!w:2!#WD,!#Uw'@!#WD0?v!w:&v!w:2!#WD,!#Uk'@!#WD6!#Uq'@!#WD/@!#WD,!sI,!#WD6!0#[&S@v!s8,!sn,!#WD,!sP,!#WD0N!s>+!#J&&!#J#23N!#J#+!#T??cQ3aQ=\!$4o'!#J,>!t:$8f0Q=i!vV$!-+]$!}4%PO1O!-#q$!#IJ~!#IJ~!#IJ7Q!#p=$@8O1S@zQ@9O2!$l40@;Q@<Q@=Q@>Q@?Q@@Q@AQ@BQ@CQ@DQ@EQ@GQ@HQ@IQ@JQ@KQ@LQ@NQ!#9$$!#8n$@QQ@RQ@SQ@UQ@VQ@WQ@XQ@YQ@ZQ@\Q!#5;$!#5%$@_Q@`Q@aQ@bQ@cQ@dQ@eQ@fQ@gQ@iQ!}Q%!}?%@lQ@mQ@nQ@oQ@pQ@qQ@rQ@tQ@uQ@wQ!yd%@!#PV_!$~$E!$xP+@!#Q'+!#[eE=!-7{&@:O2S@|O3S@}Q3a!$y],BO3S@~!%$$'!#Q|N8Q1df1O2SA!-5&&=k!t8$Q19!'mP$SA!-5&1!#Q|&Q2:!/Lt$!{X'fg!#Q~~!#Q~~!#Q~>!v5&@9!v5'Q@zQ25!{k$O2!{g?2{!#HP'!&g|+A!,2s$!#7b%A2O2!-,&0!sW'!&%P'A3!#Au$A4!#Gm0!#Fh1!%DK&!#Gg+6Y!sW'!sQ,!#Fj$p+01GO3!tG,>!#xX'Q2~!tR,!%?<'A5!u'%!#GE+!sI'!%>q'A6!#GP+33QA!-S_&Q1V!s3,!#7}&Q34!s;'!---3!t$'!$UW'A7!uw&!$}p$QA8!#Gm/Q37Q!sI&!,6H3!sr'!$U]'A9!sr&!x9$8QA:!#;>/Q3:Q!sI&!#Gp0!so'!#vQ'A;!#G{2Q3;Q!s<'!#Gn/!sb'!#vG'A<!sL%A<!sb,3Q!s<'!s\2!$V#+!-TN1!#Fy$!uC$=!#K~2!%?c,!,3P,<!sW+>O!-,v+!s=-?!#?`,A!,;/+!sH-A!-2}7!#G1$!sG$BO2SAC!wm$B!wm0SAD!#HE+!sV,E!,;D7!#GD$!sG$!#}4%A!#}41AG!#HW+!sS,H!#Ln5!0RS&SAI!#@/-AJ!#HZ+!sI,K!#Lq5@!sD+L!s8,!sn,M!t9,!sP,N!sh0A!s>+O!x00!#Gl'AP!#Lq2!%@V/!t/+!#Ga'AQ!x0/!s=,!%IP-AS!x0,!sH,T!#Dj/!si+!#H#'AU!|t&!%I_1AV!x,,!sS,W!#D|/!st+!#H7'A!%N3%A!%N31AY!x,,!sS,Z!#M^5!#H:'A[!x,0\!x,,!sI,]!#Ma5!#Hc'A^!s8,!sn,_!t9,!sP,`!sh0!#I5'AaQ!#Ma-!#H_'Ab!#Ma2J!x,3!s<,!sW$cO!-3-,!s=,!'Y?-Ae!#N,+!sH,f!x,4!sG$!#Hr'A!$;m$QAg!x,2h!#N?+!sS,i!x,4!sG$!#I#'Aj!x,&j!x,2k!#NQ+!sS,l!#NQ5!0J1/!sd'm!#NQ+!#IJ'An!#NQ5!#IP'Ao!s8,!sn,p!t6,!sP,q!sh0!0Ii&SArQ!#NQ-P!s>+s!#NQ2Q!x&3!s<,!sW$tO!-31,!s=,u!x&/v!#Nu+!sH,w!x&4!sG$R!sG+x!x&&x!x&2y!#O/+!sS,z!x&4!sG$S!sG+{!x&&{!x&2|!#OA+!sS,}!#OA5T!x&7~!#O>+!sF'SB0!#O>5U!sD+1!s8,!sn+B2!t6,!sP,3!sh0V!s>+4Q!,3#C!s%%!-34&^PSB5!&7e&t!s+$wQ<7O3SB6!&7|+!+U#'7y!-0'%!s[+!&8^'<6O1SB7O2SB8!sw37}O3SB9!s='~!%L`$B:!&8z$mQ=OQ4~O!#gL$!%Ld+B;!%Ld==Qf:!s1&83f6!+;e,B<O4f:!+Tw,!,@x8:Q57!%M3-!%MR&5!+UY5!%M7$:O2SB=!t%/!+Ue%B>!%M@~1!+L9'!%H}$!-/Q1_O2O3Q5_!%MH-B!&9LC!t_;!-2P\WO2SB@!%Im/O6SB!%OrPEO2SBB!uc3B@Q85O3!sK'>O2SBC!uf0D!ufZ!$eO@@Q5NQB!%L3'BE!t4+!$-C9!,ep9<O6SBF!#YHC!t;1G!uP%H!uPZ!w?L!w-$BB!%MZ$BI!wB6!+UP'5FO1O2SBJO3Q3cO3SBK!#SR,!wGx3aQBI!#\T'!t1B!srF!v~,L!v>I!s^%!+[R+BMO8SBN!ugE!%VC\!%T4+BO!yi;=O6O7SBP!v2`!#Xg%!+Zw'P!xM%Q!%Vk$BR!%Y-0BS!t;f89!%Vk'B!-84'B!%[#`5_!%Vk0BU!y@g!-2-gBC!ti0!}IJc!uF2V!$9|-SBW!$:1yki2m5__x10!s5$m!s+$!,G9H!s%%!--`6:!+\A1BXQ30!-/;+BY!sY&5!#T6'!sY$4!sY/Z!#SS$f=Q!-dh$!#S4-B[Q!sj'Q!-,2$[O2SB\!su,;!su%SB]!#VD'!#E/$B\!#\B,f6!sy,^!sM'7Q!+^:$:O2f@!#DT$19f<Q5`!--O/<!+]h$=O!&H:'Q1XO3SB_!t&&<O2QB_!sC&;!#DU,!s+ASB`!sMD!$=VT!&HC$m!$=b$!s+$cf0Q5s!tz&MO2SBaf2fGfN!$=y%XO!&HV6XO1f!&HI&XO1fMf7fLfRfSfVfpp+!,8G%_p+!&pa%lp+02HO!#bx$8i2n2r!#d4$ni2o2q!s2%oi2p3H2!s3%pi2q3H2!-mp$qi2r3H2!#mC$ri2s3H2!,Hv$si2t3H1!#du$!-t7$!#e%~!#e%~!#e%1i2u!-p[%!~<%uSBb!#J]+@!#_g%1XO3e!+\%4!#E{$!#r-H!#@y$@|!#4V'!#3]8Q1CQ1X!#k#$Bcf!wE%8SBdQBc!#oF~!#oF~!#oF;!#ur>!#BR9M!#?:N!#v<'!#7mB!t^$!}R$0O2SBe!#4m%=k!#n,0!#vR-p!%SG$SB!%c[~!%c[~!%c[=SBg!ux&!#vU$1!$nj3!+>l'Bh!-#c/Bh!zy$O2O2SBifDf1!$6}7!#nB+Bj!#W&&!s>'!$6}7!#nA&!#n60SBk!$6}+!#n9+NO3SBl!&3^4!sl4SBm!#nN1[!#nN%SBnQ2|Q;_!sO'o!sO,!$5u$p!%I?%BpQ2}Q@!$74&Bq!#e&+!$5_'Br!#j42!+>+,WQ?OO2Q?M!#<~-s!#d^+!$5i'Bt!#ih/?PO2SBuQ1CQ?P!#=H1v!#dO+!$5j'Bw!#iV/@!$74%@!$741Bx!#d=+!$5^'By!#iD5!$5d'Bz!#Z5-B{!#d=+!sI,|!#iD5:!sD+}!s8,!sn,~!t9,!sP+C0!sh0!#n6'C1Q!#iD-!$5b'C2!#iD2!+>A/?]O2Q?[!w@-C3!w@,!$5l'C4!#^m/?^O2SC5!w@$^!yg1C6!w@,!$5m'C7!#^^/@!$77%@!$771C8!w@,!$5a'C9!#hW5!$5g'C!-&6/C;!w@,!sI,<!#hW5!$68'C=!s8,!sn,>!t9,!sP,?!sh0!#mF'C!&/6'!|q$!#lL'CA!#hW2D!w@0jO2Q?h!w@/B!#h3+!#lD'C!&/60?k!#bu$?k!w=2D!#gy+!#l2'C!&/60@!$7:%@!$7:1CF!#gg+!#l,'CG!#gg5!#k[&!w:0H!#gg+!#k{'CI!#gg5!#l%'CJ!s8,!sn,K!t6,!sP,L!sh0!#lS'CMQ!#gg-!#kY'CN!#gg2K!w:0xO2Q?v!w:/O!#gC+!#kQ'CP!w:1y!w:&y!w:2Q!#g1+!#k?'C!-x=0@!$7:%@!$7:1CS!#fw+!#k='CT!#fw5!#jk'C!'+e/CV!#fz+!sI,W!#fz5!#k<'CX!s8,!sn,Y!t9,!sP,Z!sh0!#kf'C!$-%'!&dVm!%uiH@}!#@X&!#R@+!$[+T=j!%:s&Q=i!#=?'!$Zx9f!%T>&R!$Zu~!$Zu~!$ZuD!v?$!,m},Bi!%'_%n!,nI$!v6%i2v1x!v5$veg01_<SC\!zc&@!'5b$SC!$F0$!|B%MQBhO1SC^p+01!'hK$!s0$Q19QC^f!&Ui%i2w1z!tI$wQ!sv%19!sy$!#K:$g01_ZSC_O2!t$+f0!sw5f0QC]!sw%!sr%g01`mSC!#y,$!$TT&!0b7$Ca!ts-9f!$]3+!sy47CO2SCb!s|,!#Cd$:AQC_O2SCcg01aISCd!t-,!#Kb~!#Kb~!#KbwBM!}QCSCe!z/$!#K1%f1O2SCf!}>/SCgQ!#J{~!#J{~!#J{>O2O6!#Jm+C!+zx+k!zD+k!s@'!$`J&2~QBh!#T9$!$7^3!$Zi+ChQ!$30-C!sX%O2Q1V!s3,!#]8'34!s;'!$7^;0!t$+i!~E&!$]t$QCj!#H?/Q37Q!sI&!$2b2!$;j%SC!uT$8QCkQ!$7L3!$5g%!$7L7!'?B'Cl!sL%!$7L0!s<'!sb+A4QA3!sH,3Q!$<b%!vP$VQ!$;D&!#>}$!#4l'm!vu,@:!vc,C]!v[%!sN+!$O6-CoQ34!sA,p!vd0CnO2SCq!vJ$n!vJ0SCrQ37!s^,s!vP0C!%#I%C!%#I1CtQ3:!s[,u!ug,C]!#>V/vQ3;!sN,w!sN-nQ@:!sN,x!s_$!s=$!#JW3!y}1!#J%+!$9|3!$8J'CyO2QAB!yt1!sJ1!v=0AFO2SCzQ1CQAF!v=0!#J]1!yh6!sD%!$86'C!$&:%C{!yo4!sP1!y:-N!y\2!sO%@!sO5O!#I|+!yj/!s;+!tQ&|!yt&!s>%B!s>+}!vz0!%0?'!#NP1!#J6/!t++!#Iy+~O2QAU!vz7!'=E'!#F--!$7N$CQAX!#F-/!vw,!$YQ'!$8>7!#Iy'D!/XX%D0!vw:!&R='!#EK'A`!vw8G!sO5a!sA&H!vw7!#Iv'D!&ZY0!#Iv'D!{8%NQCOQCPQCQQCRQCSQCTQCVQCWQCYQ!#FC$C!'Kp'3p!$1w-D!&['3RO!$856!$1Z'D4O!$85,!s=,!#n7-D6!#O$+!sH,7!$858S!sG+!$G2%D8!wv0SD9!#O:+!sS,:!$858!$1v'D!-ug%D;!#3G0D<!#OL+!sS,=!#OL5!$1y'D>!#3`-D?!#OO+!sI,@!#OO5!$2J'DA!s8,!sn,B!t9,!sP,C!sh0W!s>+D!x,$!#B8+!#s'G!s%%!/=0D!s%$B7O1SDEO1SD!$#b$DG!/==4B8!s:+!$38%u!s+$vQ1E!s[%HQ7}!/=u;wO2SDIO3SDJ!sH1!%oG$:Q1HO1SDKO2SDLQ7s!/?k'DL!,bb$DM!$5'$!'F8,!uT$!$5o4!u4-!'Fs-!sF,I!sn+!sc+DG!tw&DFO2SDN!$5H$!sB%=N!u$'!$6b&DJ!&[],~!td0SDOO!$5w/O3SD!&[_?7f4!$4o/;O2f<!&[a8!$5k%6QB=!,dH68f5!sp0<O2!,dC0!/A%0SDQ!$5hY!$-uJ!//&$!$-g15JO3QB!,\/,8SDR!$0NZ!$2KZ>O6!u1BD!$2H/!tu%S!tu[!vNJ@|!$6S6@O3SDTQ5DO3SDU!$2&b!vQE!#pdE85!#tr'!sS?85!$6,0DV!vf%W!vf~Q!$/+'5G!-Ke$!$6&5cO3SDXQ85O3SDY!vqL!$34\!$0U'!zO;?O6O7SD!&`_`!$31-6{O2SD[Q5!+x]%!&bn+D\!t3fBQ!$3%'D!/>G'D]!t$f5GQ!,jR4D^!t$`!$@<$!$1c+D_!xYw!wE&!u<%J!/@,9!s%C!/3FDSD`O2SDaO3SDb!%GS&BO2!'V+[!sl,CO2O3SDc!#bH4!x>X!$:R$DO2SDdQ5?!zB,!#41_!w,&cQ!uy%e!$nM0Df!uoNe!&gM0O8SDg!%Jm0!$7jx!s+$mi2x5__x1!/?Z$xi2y!s5$!#_V$!-}a$!$8#N!s%%!$7R'8!#Qd'f6!$5_$!#EW+h!$7R%>Q1Cf=!#TK0Di!$7R+!#U`,f5O2SDjf>O2SDk!#Kx+!#R1+f>O2Q1Cf>!sv2l!$8J/<Q1[O2Q19QDjf?O2SDm!ss+1!$7q&=O2fBO2SDn!#c/%?!$7t$:O2SDo!s:+1q!$8A$SDp!s:,!,nQ'Dq!v$&?Q1XO3SD!%hp'9!sQ%!|V%s!|K$!,nA,9QDs!#d,$D!+k|%!sl$>f?!%;m+9f<!se&u!$9H$!ve$9QDuf>O2!ut/v!s/%!s+b!$97`!#i0$y!s+$!$9C5OO2SDwfOfV!$9A%[O!$9A,!#Q0%[O1fHfI!#ow%!sH$3!s>'Pp+02YfWfNfTfUf[f\fsp+!-7N%bp!%>?%2Kf]!#LI$!#b?$8!#aa-i2z2r!|h%zi2{2q!s2%{i2|3H!sQ&|i2}3H2!-j`$}i2~3H2!0&m$~i303H!}J%30i313H!}]%3!$:$$n!s+$!//z$!0/:$!0&w$!0'0$s!s+$!$:2~!$:2o!{+,33!#dB'C_O2SDx!#n,5Dx!#m5'e!sg$lQ1MQ@9O1SDyQCdQ@9QBgO2O6g01bdSDzg01cDSD{!$xt&O1SD|g01dXSD}!s;%QBbQBdQ2{!#_O&!#U2%@!}X$~Q2}QC!-dl/QCmQCoQCpQCrQCsQCtQCuQCvQCwQ!#_p0!'\7,!#OG97~O3!#O{$E0!#O%,I!#PE%mQ80!#NJ$E1!#NJ0SE2!%%<N!#K:[yQ!$Uo%E3!#JP~!#JP:5B!$UQ&E4!#JMb!#J'E!$?w,!t1&!$T$/!$M/&!'_#V!#:D$3!#zQ%!#9L-E5!#:D83!-xK$SE6!#9L'!zM%!#5A$!%#\'SE7!sE&!#8+$3!#8r$E8!#6}Ebf0QCff2f1f6f7f8O6SE!#3>$8!}|Mi326__sat0pB2132O5!#oz'Dy!#or5DyQD|!}}&O@!vG$!%V;+2!%~z+!%MF$!%QK5!+>:+!%Mv5!%QK?l!%QK+E:!sg6E!+2+&O2!t\3!sl2!%QK7!sM6!%QK<lO!%QK'E;!tZ7;!%QK7!t=-!#s`$a!vB7Ca!vB+!#t82a!vBBm!vB-<!sg6E<!vB9k!sl4!vB8!sM6!vB=m!vB-=!tZ7=!vB4!%Te3np!%S_'!1CH+p!#9J&!$#<'!1\Y$E>!vl'!%TI2o!sK$!%TI%M!#?3&1o!%TI$M!#7;$?Q!#wo0:Q77O1SE@O2SEA!$A_%mfI!$#F/BjQBkQBlQBmQBnQBoQBpQBqQBrQBsQBtQBvQBwQBxQByQB{QB|QB~Q!$>;$!$>%$C2QC3QC4QC6QC7QC8QC9QC;QC<QC>Q!$:K$!$:9$CAQCBQCCQCDQCEQCFQCGQCHQCIQCKQ!$6a$!$6O$!#kWL1!%Bvb!#Lu'!#Nz$!vL%BO3SEC!#76'!%C7G19f!se'!&gl$!$Km-RO!%CA~!%CA~!%CAFE?O1SEEQEA!%:X2!yu~!yu~!yu0!$9YW!%BlPECQB@O3SEFQ3aQ!%BSX!%BI'19f1!zF&!'Ww$Q!%BJ>p!#K`'RO1fiO!%BJ~!%BJ~!%BJDEA!#H0%9QEEQ25!zt$O2!zp?!%BJ-3O!vt'H!#Hx-EH!%BJ:5!sW+!%`0$SEJ!wM-0!%Aw-!%AI$p!$Q~$!$S4+:R!#{q'!sQ+!$R$$p+01I!%BJ-?M!sQ,!%BJ,6!tR+!'lk$!%BJ57!sI+LQ!$&v-EL!#<X%Q1V!s3,!#~x-!s;&!$1j;8!t$+M!uw&NO2Q1CQEN!#E[/Q37Q!sI&!%BJ;9!sr+O!sr&P!wI%EP!$#:3!sI&!$1|8:!so+Q!x5&!$#M/!s<'!%BJ7;!sb+R!sL%ER!$#Y-!s<'!s\2<!s\&!sC+!$'M'!$-s'ES!$/L2!&o},!$/L,!%?z'ETO2QA!%g\-EU!$'S+!sM,V!$2i0{O2SEWQ1CQC{!wI0SEX!$'\+!$/7'EY!wV0AL!w9%AL!#~O0EZ!$'P+!%@;'E[!$2O,|!#~=-E!%<S,!$-w'E]!sU-!$W&&!&oq-E^!u},!$/='E!,jC'!s>$C!s>+`!w-0!$/#'Ea!$/X2!&oq/!t/+!$Qo'EbO2QAX!w-/c!w-,!sM,d!$&x/!$-n$CQD0!$&f0Ee!w',!$/C'Ef!$&f/A^!w'&^!w'2g!w',!$R<'E!0B%,D1!w'0i!w',!$/''E!,/<,D!0wv%!&ob/Ek!uz,!$/I'El!w'0!$RA'EmQ!$/7-!$Qk'En!$/72LO!$/76!$Q`'EoO2QAj!w'/p!$-}+!sM,q!$-}8!$Ql'Er!#3e%r!w=2s!$-}+!sS,t!w=1o!w=&o!w=2u!$-k+!$R<'Ev!$-k5!2a=/!sd'w!$-h+!$R2'Ex!$-h5!$R8'Ey!s8,!sn,z!t6,!sP,{!sh0!$3W'E|Q!$W9-!$2]'E}!$W92SO!%?z6S!sW+~O2QA{!w^-F!0rs,!sM+F1!%?h8!$2:'F2!w^%F2!w^1F3!$W]+!sS,4!w^0B1!w^%B1!w^1F5!$W]+!$2b'F6!$W]5V!w^6F7!$WZ+!$2X'F8!$WZ5!$2^'F9!s8,!sn,:!t6,!sP,;!sh0X!s>+<!%?VJ!%=b,!%;tD!%:]D!%8?D!%67~!%670EBO3SF=Q5?Q!%5f~!%5f'F=!#_;@W!#tI~!%,+UBXQBZQ!%'n3E@O2SF>Q!%']3F>O2Q!%'J'!%%y~!%%y4!%%o1ZO!%%o6Z!%%o,Z!%%o1rp+!/%C%ap+!+1Z%np+02J!%%o&!s+$!#n4~!#n4~!#n47!s+$!#KwA!s+$uSF?!#4<+!#L''!%%5GBE!%$c;35!%$X'F@Q35eSFA!#[W~!#[W~!#[WV!#4v9!%$[O!#[`'!%$[F!%$Q'EG!#T40!#[b-p!&s:$SF!zJ%!%$Q~!%$Q~!%$Q8FC!ux'A!%$Q720!#Mn&FD!%$Q/F!-C<&O2SFEfF!%$Q:!%o<'FF!#?k&!s>'!%$Q$3I!#5\-SFG!%$:+!#T%+PO3SFHQ2|Q4!+3M&FI!#T#1[!#T#%SFJQ2|Q<w!sO'K!sO,!$~d$p!&iQ%FLQ2}QBu!sO'M!#K]+!$~N'FN!#Oe2!,WI,WQ@OO2Q@!%#{-FO!#KK+!$~X'FP!#OS/@PO2SFQQ1CQ@!%#{1FR!#KN+!$~V'FS!#OS/B}!#BW%}!#BW1T!#KN+!$~J'FU!%#{5!$~P&!#BW/!+xr+!$~p+F!+xr,A?!sD&!,W7-FXQA>!sD$BQ!#O>-!$}m'FY!#O>2!,Vk/@]O2Q@!%#B-FZ!v_,!$}w'F[!#FG/@!,uv$Q@!%#?1F\!v\,!$}r'F]!#F5/C!'DE%C!'DE1F^!v\,!$}f'F_!%#?5!,Vk6F`!v\,!$~4'F!/zP,A!,_+&!,VY-FbQAQ!sD$!,^`0!#Qt'Fc!#No2F!v\0jO2Q@!$~^-Fd!#N]+!#Q~'Fe!v\1!$~^%@!$~^1Ff!#NK+!#Q~'Fg!v\1!'Cg%C!'Cg1Fh!#NK+!#R3'Fi!#NK5I!v\7j!#NK+!#R;'F!'DM,Ad!sD&J!v\/lQAc!sD$gQ!#Mm-!#QM'Fm!#Mm2M!v\0xO2Q@!$~$-Fn!#M[+!#QE'Fo!v\1!$~$%@!$~$1Fp!#MI+!#QE'Fq!v\1!%p+%C!%p+1Fr!#MI+!#QC'Fs!#MI5!#Pq'Ft!v_0u!#ML+!sI,!#Rj,Au!sD&Q!v_/wQAt!sD$!&5v$!#=87!+bzxEC!$BhSEF!$BR4!&YzWED!'9p-QE!#:i+!$}{BT!$}{~!$}{~!$}{TFE!$}{$20!$}{-!v0$veQ!$}q'1W!#8w%x!v~,1MQFDO1SFy!#|-$!#}0&nQ19QFy!$}q&!t:$!$}l0!#Gq&!$}g5!sm1f0QFxO2SFz!sp/!$}e0oO1O1SF!#Z%$2!#}r%!sc&!#}b$!s^%!#@_$;U!$8o$F|Q!$}G'o!$}G1!#HN~!#HN~!#HN&CeQCgQ!#FG~!#FG~!#FG>!${u$!xS'm!z#$!,PQ'2~!#F,&!#pr51!#F_'}!#lD/F!1:K&Q1V!s3,!#U9'34!s;'!#pr;2!t$+!,Pj$SG!#hJ%G0!#Cz/Q37Q!sI&!#pr2!#t~%SG!#_Q%G!#_Q0Q3:!sI'!#p`84!tQ'G2!#Cv2Q3;QG!$|B2EJQEI!sH,3Q!#uv%!vP$VQ!#tX&!#<[%!~Y&G3!vu-W!vc,Fx!v[%!sN+!%^J-G5Q34!sA,6!vd0G4O2SG!u~$G4!vJ0SG8Q37!s^,9!vP0G4!vE&4!#<M0G:Q3:!s[,;!ug,Fx!#<4-G<Q3;!sN,=!sN,!tU%!sN+>!s_$!s=%!#Fs2!y}1!#Fp2WQAIO2QC{O!$wP5!$y{+!${L-L!yL%AL!v$0!#Fg1!yS3AO!v%%AOQ!$w>8!#r=&!xk-_Q!$w>6B!sO5`!#FI4!#GD+!#rH'G!%FJ0D!s>+@!vS0!$y_+!#JE0!#Fg/A[O2QD0!vS7!$yW+!$z}-!#J?%A!#J?0!vS,!$yd+!#n$-!'-m%Aa!vS:!'b{'!#B6'El!vS8I!sO5m!sA&J!vS7!#qp'GA!vS0!#qp'GB!zm$mQFnQFoQFpQFqQFrQFsQFuQFvQ!#CR1!#Ji'!#lz'GC!#Ji2TO!#rZ6!#l]'GDO2QD;!}k/E!#J{+!sM,F!#rZ8!#li'GG!#5M%!,G~1GH!#K5+!sS,I!wX0DA!wX%DA!~02J!#K5+!#m<'GK!#K55!#lj'GL!~I0M!#K8+!sI,N!#r]5!#m;'GO!s8,!sn,P!t9,!sP,Q!sh0Y!s>+R!wa$!$zGo!$w/$!s:1<7!$z#1DHQ!18f6!$Os$!$PH-!$zO'!3_4$7~O3Q!$yMM!tZ,!&0;/!$QL'sO3SGS!$yP3N!$yP&!#=F$!$xn5GT!#KV'!$w9D!$v&D!$tU~!$jl$@Q5?Q!$t9,SG!%wsC!$rR~!$rR0EB!$rR$!$r6M!$q,D!$pBD!$obD!$o&D!$nUD!#PXC?!$lB3!z5$!#t;2!$i]~!$i]2!s+$x!s+$!$iKZDhQ!$he-1WQ!$hQ+SGVQ!$h23E@O2Q!$h$,DnQDoQDpQDqQDr!sP%!$fj+!}P&!$f%~!$f%c!$ew/]O!$ew4]!$ew/!sH$3!s>'Pp+02[!$ew/up+!/6R%dp!$OQ%2M!$ew$Y!$ew6!s+$z!s+${!s+$|!s+$}!s+$~pB213!$Wp$!$eH~!$eH~!$eHJ!#N+&C_O2SGW!#U\5G!#J=$O!$eH0EAO1SGXQCdQEAQFCO2O6QDzQD{!#Up&O1SGYQD}!s6%QF?QF!&}X$!#I&$Q2}Q2}QG7!z//QG3QG5QG6QG8QG9QG:QG;QG<QG=Q!#I@0!|z,!$d4O!$cI~!#9D,!$c0d!&8:,!$b^k!$bD-1WQ!$b3,2}Q!$ax'!$akHQ!$aZTpB2132SGZ!$aS,GX!}e$!z0+m!z0$XQG!,Cw%!$aS4!zz'E>!$]t'!$m91E>!$]tAn!$]t+G[!sg6G!+<[&O!$]t0l!sl4!$]t7!sM6!$]t<nO!$]t'G\!tZ7\!$]t5!u}-F{!u}+!vd2F{!u}Bo!u}-]!sg6G]!u}9m!sl4!u}8!sM6!u}=o!u}-^!tZ7^!u}2!$`q22!tB$!$`/$!'6X820O1O1SG!04H+!#5?2!04H,!$a0121!sg$!$a0%O!#:D'1!$a0$OO1O3SG!-0E+!%}e$!%/R,7!'6H'SGaO2SGb!sE&2!2`H$Gc!u5$fK!#cK/FFQFGQFHQFIQFJQFKQFLQFMQFNQFOQFPQFRQFSQFTQFUQFVQFWQ!#x31FYQFZQF[QF\QF]QF^QF_QF`QFaQ!#u#1FcQFdQFeQFfQFgQFhQFiQFjQFkQ!#qs1!#R8L1!$aLq!vY%dO3SGe!$aLU!se%fO2!#4}$!$+h'T!$aL~!$aL~!$aLGG`O1SGgQGb!$YZ2!yu~!yu~!yu01!$aL~!$aL$Ge!z<'cO2SGhO3SGi!$aWj!zQ%j!t&$!$aW?r!#3z'TO1fkO!$aW~!$aW~!$aWDGb!v+%19QGgQ25!{#$O2!z{?!$aW-5O!vt'k!#E>$!#hv%k!$aW:7!sW+!%ga$SGm!wM-0!$a+-!&zU$p!$3Z$!$aW+;f!#b]'!sQ+!$3\$p+01K!$aW-@!$aW88!tR+n!#hd2!$_a-!sI%oQ!#oc-G!/_H&Q1V!s3,!#eR-!s;&!#oc;:!t$+!/$h$SG!'9'%Gq!st&!sr'7Q!sI&!$aW;;!sr+!+kN$SGs!wI%Gs!#e~3!sI&!#ou8<!so+t!x5&!#ou0t!sb2!tS/=!sb+u!sL%Gu!#fE-!s<'!s\2>!s\&!sC+!#im'!$_p'Gv!#mE2!'qk,WQANO2QAL!#e\-w!#is+!$_z'Gx!#mK0O!w4%AO!w40SGy!#iy+!$`/'Gz!%m40!$8m%C!$8m1G{!#j#+!$`5'G!&9%,G?!#e8/}!#j,+!#m&+~!sU-@!sD&!'qJ-H!#j3,!#mH'H!%ex0E!s>+!vq1!$4^'H3!#mc2!'qJ/A`O2QA^!vq-H4!vq,!$4h'H!,AS0!#m3$CQAa!#i=0H!&9C,!$4h'H!&9C0D!|Y$8QD2!vq1H!&9C,!$4f'H!&9C,G!-uJ/H:!vq,!#mH'H;!sU-B!sD&!'p~-H<!vq,!#mf'H=!vq0!$5I'H>Q!#mT-!$4s'H?!#mT2N!vq0qO2QAo!vq/@!#mB+!$4}'HA!vq1!$`d%A!$`d1HB!#m0+!$4}'HC!vq0Ey!vq%Ey!vq2D!#m0+!$4x'HE!#m05!$_<'HF!w'0G!#m0+!sI,H!sg,D5!sD&R!w'/IQD4!sD$8Q!$9B-!#p5'HJ!$9B2U!v_/B3O2QB1!v_/K!$9B+!#p,'H!+b40B!1'x$QB4!v_2M!$9B+!#p,'HN!v_0F!2ap%F!2ap0SHO!$9B+!#p$'HP!$9B5!#oV&!v\0Q!$9?+!#ov'HR!$_e5!#o|'HS!s8,!sn,T!t6,!sP,U!sh0!2j4&SHV!$_e~!$_e~!$_emGdO3SHW!$_e~!$_e/HW!$_e~!$_e~!$_e/GaO2SHX!$_e4HX!$_e~!$_eO\O!$_e6\!$_e,\!$_e1tp!&bQ/gp!#Ws%2L!$_e~!$_e~!$_eoH!xq+VQGb!#D:+!&atgGh!#VEAQ1CQ1X!#Oa$HZ!$`B'H[QHZe!#ZJ~!#ZJ~!#ZJV!#5P9!$`?O!#ZS'!$`?OGj!#Rt0!#ZU-p!'uE$SH!0>U~!0>U~!0>U=SH!,m8&!#ZX$1!$`?32!#LV&H^!$`?/H^!zo$O2O2SH_fH!$`?:!'N^'H`!#O}&!s>'!&aj7!'M@&!#R}0SHa!$`V+!#S$+RO3SHbQ2|Q9!'q8&Hc!#R~1[!#R~%SHdQ2|Q>M!sO'e!sO,!$_?$p!'rc%HfQ2}QFQ!sO'g!#Jq+!$_%'Hh!#Nd2!-Qt,WQC0O2QB!1`F-Hi!#Jq+!$_3'Hj!%1'01O2SHkQ1CQC1!#Ng0Hl!#Jt+!$_4'Hm!$=:0?!#CH$A?!#CH1n!#Jt+!'M`'H!,m6,Cy!#C9/p!#Jt+!%3}'Hq!$`G,!,&I&!-QS-HrQET!ss${Q!#NC-!$^u'Hs!#NC2!-Q//C?O2QC!+D{-Ht!vP,!$_#'Hu!#Fo/C!+D{%C!+D{1H!&dz,!$^}'Hw!$=40!-YZ%A!-YZ1H!&dz,!&^W'Hy!#F1+C~!vM0z!vM,!%3D'H!,m[,A!-]P&!-Pf-H|QEbQ10QD0Q!#Mw-!#P|+}!#Mw2H!vM0LO2QC!+D6-H~!#Mw+!#Q-'I0!vM1!+D6%C!+D61I1!#Mw+!#Q-'I!$@[1!2O]%A!2O]1I3!#Mw+!#Q;'I4!#Mw5!#P{&!v\/I5!#Mt+!#QC'I!%'c,Aj!sD&L!v\-I7QEoQ10QE!'G{0!#Pg'I8!#Mt2O!v\0ZO2QCX!v\-I9!#Mt+!#Pq'I:!v\1[!v\&!/CM1I;!#Mt+!#Pq'I<!v\1u!v\&u!v\2=!#Mt+!#Pl'I>!#Mt5!%1S'I!#YM/I@!#Mw+!sI,A!v_-!#70&S!v_/BQE~Q10QF!vA%!#=17!$`8xGe!$`8SGi!$`8iGf!$`8/Gf!#:b'!$`8BV!$`8~!$`8~!$`8TH_!$`8%2!$`8?Gc!#8h$IC!v~,1MQH^O1SIDp+02!#>m$!s0$Q19QID!$`8=!#HD&!$`84!sm2f0QIC!sm1!$`5/2!u&$!ta-9f!+<1'!sq5!#|z&!sq%!#@h$<m!$3o$IE!$`H'!#|r$!#HW~!#HW~!#HW5!$`H$H!0^#~!0^#~!0^#@!&]?,IE!$&g'o!xj'1o!s@'!$&g&2~QH^!z>%!#oz43!#G#&IFQ!#oz-I!&UY&Q1V!s3,!#V3'34!s;'!#oz;4!t$+!%Ys$SIH!#9W$IH!#D'/Q37Q!sI&!#oz2!#t-%SII!#9U$IIQ!#oh3!#tQ%!#oh76!tQ+J!sL%!#oh0!s<'!#kj+mQGl!sH,3Q!#t~%!vP$VQ!#s`&!#=&$!#3$'K!vu,Gc!vc,IC!v[%!sN+!#o<-IMQ34!sA,N!vd0ILO2SIO!vJ$!$]]0SIPQ37!s^,Q!vP0I!%QM%I!%QM1IR!vH$!s['S!ug,IC!#<[/TQ3;!sN,!%%A,ILQGc!sN,V!s_$!s=$!#G33!y}1!#G02WQC|O2QAO!$]26!$_K+!#JT-}!#?}%!2{U0!#G#1!yS3E!-uA%E`Q!$]28!#qZ&!uZ,H1Q!$]26D!sO52!#Fp4!#n2+!#qe'IW!yM&!s>%F!s>+X!vS0!$_A+!#J]0!#G6/D1O2QAa!vS7!$_K+!%S~-!%K/%D!%K/0!vS,!$_X+!#m{-!-tZ%Em!vS:!#G#&!#B]+H=!vS8K!sO5>!sA&L!vS7!#qG'IY!vS0!#qG'IZ!z-$8QI9QI:QI;QI<QI=QI>QI@QIAQ!#Cy1!#K8'U!v}5!s>$V!v}0CO2QDA!v}2!sN,!v}4!/Hz$QDD!v}5!s\$W!v}7G!$h3%G!$h35!s\$X!vT4!#J{'!#m''I[!w73!sF0!$_x5!#mN'I\!s8,!wI0!sM0!sb0[!s;-!$_oX!&Vi,!$\y~!$\ykGh!$\y1!t`D!$\v~!$\v/Gd!$\v~!$\v~!$\vE!&HF\!$]/+GO!&K9fHO2!-xU6!$]w~!$]w~!$]w$Gc!$]w,!$]t4Ga!$]t@!#EG&Ds!w+$!&Er3!#EA&!$^0~!$^0q_O!$^04_!$^0/!sH$3!s>'Pp+02]!$^0/wp!&D|&fp!$Lh%2O!$^0$[!$^0~!$^0~!$^0~!$^0'!#KU&!#Q?$!vO$!#ST2]!#Rf'!$^0,GbO1SI^QCdQGbQH]!$^0,!$@A%O1SI_QD}!s6%QHYQH[Q2{!#FS&!#=V%GcO2SI`Q2}QIO!z:/QIKQIMQINQIPQIQQIRQISQITQIUQ!#Ft0!$^;~!$^;^!#:^$!&BE~!&BE'!#xH,!t1&!$^ewGc!$^e-I`!$^e~!$^e/!$^b,I^!#Sj6^QI!2ot%!$^b:!$YU+20!$[1+Iap!$XI4I!1e99n!sl4!$[17!sM6!$[1;!'2b$!$[1$Ib!tZ7!1ef2!uI91!uI-c!v?7c!uI9o!sl4!uI8!sM6!uI=1!uI-d!tZ7d!uI0!$]R32p!$\Q'!$]R-!t0-2!ud-e!#4a6!12R+g01f4SIf!t11!sl%!sw,3!sw&SIgQDK!tN$!#_l/H`QHaQHbQHcQHdQHeQHfQHgQHhQHiQHjQHlQHmQHnQHoQHpQHqQ!#tU1HsQHtQHuQHvQHwQHxQHyQHzQH{Q!#qX1H}QH~QI0QI1QI2QI3QI4QI5QI6Q!#nL1!#NBK!#@88!%&w'7z!-Vm2Ih!$,^+!&z44!&ya'56!&yx,!&yN$3O2!+1B-!+13;6!s6':!sU2!s?'=Q!s?1O4SIi!#7zB!#FP:!#IVJ!1_[-E!-W'1Ij!#G_Y=V!&r7:8O6O7SIk!#8gC!u'?!-Ui$!+$n+Il!suC!,7'f!#IDC!1Yo,SIm!wFL!$cm'5B!1KN$In!wI+!#I`m!,6{9!1Xa66!1ID$!#_Y+o!#4@%5Yf4!&j[$SI!&h2&6!&hZ$2O2SIq!s:+1q!sN'!%$,&6Q1XO3SIs!s6'f5O3SItQ18f6!$=v$!#4>$u!#WB&!#Hxi!,7b1VO!$=713!s<+4!s0&f7fnp+01Yp!%uo-2RO=!#=b,!$_[~!$_[~!$_[2!#8C~!#8C~!#8C5Q!$:b~!$:b%8Q!$:bV19f!#<]&v!{E-!$:l%!z@'!#>#$!'~y$!$:i~!$:i~!$:i8Iw!y~<!$f:%!uz$7!#?{'x!#MH-Ix!$f:5!sW$9!sW+y!#iV%z!#3D0!$9>1!,+{&!$:{+<~!#d9'!sQ+!$9@$p+01M!$f:-B}O2SI{!sT'~!tU,:!tU+|!#nB2!sI';!sI+!%Vz0I!%Vz-I!%Vz6I!%Vz<!t$$<!t$+!%Vz%J!%Vz%J!%Vz4I!%Vz8!sr+=!sr'J!#mF%J!$^L%J2!#g]3J!#nY23!3r?+2>!so+!'S4&!#g^/!s<'!$f=2!sb$?!sb+!%Ug$QJ4!#gX-!s<'!s\2@!s\&!sC+!#oK'!#r8+!#rx0!,$a,WQE_O2QC}!#oK6!#rB+!wH-!#rB$CQE`!w'4!s\%!#rB+!%W\-!+6P%G@!#oK9!#rO4IW!#oK7E!sO5!$:j&F!#oK6!#r`'J5!vX'!s>$G!s>+6!vS0!#r8+!#rx0!,#z/ElO2QD2!vS7!#rB+!#ny,!#rB$CQEm!#ny4!s\$!#rB+!#ny-!4;v%G!4;v9!#rO5IY!vS8L!sO5Z!sA&M!vS7!#r`'J7!vS0!$:j'J!$ax'!zB$O!vS5!s>$P!vS0{O2QEy!#rN6P!vS8|!vS&|!vS5!s\$Q!vS7D!3EJ%D5!#rN9R!v&4!#qD'S!uU+9!#rN7S!sa4D!sA'T!ve-GDQ10QG!0_-'!#B=&!vA3!s>$W!vA/F;O2QF9!vA2!sN,!vA3F!/`i$QF<!vA5!s\$X!vA7H!3oO%HS!vA5!s\$Y!vA8!sA$!#t_+!v>1!sC1!$dx4!#u&&SJ:!s8,!z70!sM2!&E\0!2MT&SJ!&E\E!%Ti1!+]s7!s/%GS!+]|'!%T[-!+]k'!+]]'DIQ!+]X$O3Q!'#53J=!#SIE8!#SI'!+\`'1!sO;:!'Mz$9O4O4SJ!$g&e!s_;!'$RD^!'$R&J?!#dr~10QIn!$g=~!$g=/!#Pw'!#dr8!#UJPBOQ5fO!'@qC!+SXD!+RxD!+RKg5!+RKg!#UN$8!+RK3!+Qv1J@!#wXw!2qrI!#U9&3Q!3Y#,J!+}E%f:Q!/dV$!$7P-JB!#wJ/4!#Bn%C!#Af'f9!1x@%JD!#4l'!#72$JC!#H{,f5!sy,E!sM'!#VI&8!+PN&8Q8If7O2!/rt%!s`%9O!'>i&:f;O3Q8L!sf%!s+ASJF!sG>!#x%T!$lY4!$lW&^O!,g&6!s<$3!s0&fMf7!$lS%vp!&M5/ip+02:!#8z$!#N`$!$lS~!$lS~!$lShJG!#W-~!#W-~!#W-l!#3n@!2C4$!'Tp'JH!#b>IWQ10Q8Q!$,6%DKO2SJIO3SJJ!sw0!#WtF18Q<=!'J'$JK!}\$9QIv!sz$!4iN2!#W}21n!#W}~!#W}~!#W}>!$t0fJ!+lX+!$t0?DKO2!$t,'J!+?m$!$$c&!w0%4!#S='M!$l|/JM!sc$O2O2fK!$ly:!,:c'JN!#7n%!s>+!$ly-3K!#YU0SJO!$lj+!#YX+TO3SJPQ2|Q:Y!sO'Q!#YV1[!#YV%SJRQ2|Q?T!sO'S!sO,!$kS$p!+PP%JTQ2}QHk!sO'UQA=QA@QAAQADQAEQAGQAHQAJQAKQAMQ!,6#$!,5m$APQASQATQAVQAWQAYQAZQA\QA]QA_Q!,1J$!,18$AbQAeQAfQAhQAiQAkQAlQAmQAnQApQ!,+p$!,+^$AsQAvQAwQAyQAzQA|QA}QA~QB0QB2Q!,$>$B!%bJ0!$`Uk!29RHJ!3sP5!0gm]!27x+Q8V!yk+!0gZOXO!#{p$fT!z`%T!sA2!%`E%fT!s;,!/|?~!/|?~!/|?B!w#$!$`j&!$`I'D!&66$SJV!~A-MQJMO1SJWp!#gH$!#~8%2!~=$W!$`I=Ig!#[k$C_O2SJX!sy+!$`L$2O2SJY!ss-f0QJV!ss1!$`O&IgO1SJ!+HV$7Q!s\3!#Dk$O!$`:+JXQCdQIgQIwO2SJ[!$-K'JXp+0!1?%$!sg$!yd$JX!sh+Q2~QJM!#`>2!y:'5!#5:'!+oS+Q33QJ\!sg&Q1V!s3,!#V<-!s;&!#dt;6!t$+!%c<$SJ!&2u%J^!#`o3!sI&!#dt2!#i'%SJ_!#FS$J_!#VV3!#iN&!#db78!tQ+!#b2$!#db2`!sb2IzQIy!#V:-!#i{%!vP$VQ!#hZ&!#Yt$!yn+a!vu,DK!vc,JV!v[%!sN+b!#xO,JcQ34!sA,d!vd0JbO2SJe!vJ$b!vJ0SJfQ37!s^,g!vP0Jb!vE&b!vE0SJhQ3:!s[,i!ug,JV!v1-SJjQ3;!sN,k!sN-bQDK!sN,l!s_$!s=$!#8XO!#]J'!#cR+!#]J0!,Bg/?sO2Q>q!#]J6!#c\+!#]J,!,dL$CQ?v!#]J9!#c\+!#]J,!+UR$8Q?y!#]J9!#ci4@x!#];7M!sO5y!sA&!,A>,QCUQ10QC!$[='!#c-1!#cn0!,@l/HFO2QE|!#cn6Q!v/7!#c8$CQD5!v/5!s\$R!v/7!+4[$8QD8!#cn9!#c34GD!#c\7T!sO5!4w=&!,?C,QD>!|I$AQ!#jL-WO!#my8X!v/,!'7f,X!sT&O!,M},!s:,!vM0!sB0!#4k3!sD$Y!sD&SJ!#j|%Jm!}<0!#j|+!sP'!#r]3!sD$Z!sn+!+Cy%Jn!#k69!sP'!#4u0!sA$[!sA'!#kE6[!s^4!tK+\!tK+o!s8,!#52-!sM3p!se0]!s>+qQ!$[46!$Q/A!#dX1<7!+6:%!&<0'|!#di&sQ7x!+3d+Jr!#d/0s!#d/E4QB<!#d/G5!,BK$3!sC18!2p~/!2ps2Jt!$8>Y!#d1EfQ!+,G%Ju!#d1~10QJ!,<@,DT!+,-$Jv!#d?b!+0ygB!#Gx&QBF!v'%w!v'~Q!$[n+dQ8A!+0L-DXQBJO3SJx!v6L!,;@a!,:z$!+-w+Jy!#fHd!wO:!+#\QB@!$^2H!$^+u!3d<@!s%7!#eK,9!#7N/SJz!#eK+!#By,f4O2SJ{f:O2SJ|!#5j+!#8Z+f:!#dx$!sn'}!sn,IuQ19QJ{f;O2SJ~!sd+1!#e[&9O2f?O2SK!%s]%f;!$<~$9O2SK1!s:+1qO2f<O2SK!/_L,7!'}K$K3f8O2SK4Q!/iQ%QK!,9g&O!2mw+<!'~,-9!s`&5!0Yv-QK5f;!s\%!u@&K!3g@2!s+G!$_fZ!3h625sQ1Cf!3A4$SK7!$_g0aO!$_g/4!s:+3!s0&!$_Y$_fW!$_W'yp!&>\&h!$_M$]!0YB/!$_M~!$_M~!$_Mz!#Ok&C_O2SK8p!#RX4K8!#Qd'!$_M&JZQJ[!$_='Ig!#WK$1QD}!s3%QJGQJLQ2{!#JV&!#ER&KO2SK9Q2}QJ!-Ub/QJaQJcQJdQJfQJgQJhQJiQJjQJkQ!#Jw0!$_:~!$_:^!#<;$!$_:~!$_:'JI!#yF?!$_:jDK!$_:-K9!$_:~!$_:3O>!ti$!'x{320!$Yf3!$[^6!sM7!$[^<2O!$[^'K:p!$ZT4K:!$[^1!t7-1!sp03!t^;!sM6!t^=3!t^-;p!#Zf4K!'x}-!$]<34p!$\6'!'u[/22!t304!ty/!$\u25!sH$Q!#[W/71O2SK<!#gP$23!#iW/JNQJOQJPQJQQJRQJSQJTQ!#g`~!#g`z!s%/!$\Z,!$[#D!$Y{D!$YDD!$Xo~!$Xo+!$XBY9aO3SK!'OG&!#Cvo!$XB9IoQIpQIqQIrQIsQ!$W&/!zK%!2^['!#@<i!$W&1!,Pk33!s<+4!s0&f7!,P_62T!$W&~!$W&~!$W&K!~P~!~P~!~P+Q!$W&~!$W&%9c!#~4M!$W&0!{E%?O!#~'8X!$W&$4O!$W&~!$W&~!$W&>K@Q2{QK<!#Df-K<!$VX:7!#:7'!&\|$SKB!~r1!#|v8!0P[+!#|s,8!%jn9!-6}&!t#3!#}#&!#|V+U!-<j/!&>m5:!sQ+N!sQ/>T!sQ5!%hq$p+01O!$X+-A!y'+!$X%/<!u~+C!#a2%!#r33=!sI+DQ!#d[-K!';s&Q1V!s3,!#dM-!s;&!#r3;>!t$+!0oB$SK!0w4$QK!+}z4!sI&!$X%;?!sr+!%O8%K!2i&%KH!#dU3!sI&!#rE8@!so+!'/W&!#dY/!s<'!$X%7A!sb+!%N|%KJ!#dS-!s<'!s\2B!s\&!sC+2!+~@/W!#i-4!+~@,WQH1O2QG@!#hh6!$Vm+!wH-H!#Nf$QH2!w'4!s\%!$Vz+!%N~-!'F-%IX!#hD9!$W$&!#hD5!$W'&!#hD7GO!#hD;H!sA&SKK!s8,!#hD4!sM'!sb0I!s;-!vn+!#rH+!$XD0!,I+/H=O2QG!,,r7!#rR+!#p#,H!+Zh$QH>!#p#4!s\$!#rR+!#p#,I!5U\%IZ!vn:!#r_4!ug+!$WF&!vn8N!s^4!v2+!%j|'KL!s8,!vn5!'uz+!sb-P!s;-D3QD6QD7QD9QD:QD<QD=QD?QD@QDBQ!+}2$!+|x%~!#A%+!w@3!s>$Y!w@0UO2QHS!#wJ6Y!w@8V!w@&V!w@5!s\$Z!w@7J!-I6%J:!#wJ9[!w@8!sA$\!w@:!sC1!$Un4!3rs&SKM!s8,!w@0!sM0!sb0^!s;,!#cEA!$TP,!$SUf!$Rj~VQ10QK!'sh~!'sh0K!'sh@!$O#~!$O#CJAQ!$NO3!#9<$NQ!$N>3KNO2Q!$N''!$L}~!$L}/`O!$L}6!s<$3!s0&!$L}'Zfxp!&:M-!+cV$<!|1%!$L}~!$L}~!$L}nKO!#M%~!#M%~!#M%l!$LPP9c!+Ga$KP!$LES!$L:'K?!#>O%b!#M5@0!#M5~!#M5~!#M5>QF@!wq$!#l0&!uh%6!#F-'Q!$Jr/K!+AV$O2O2fM!$Jr:!-]&'KR!#L}/9!#L}04]!#Ln0SKS!#Lq+!#LF+VO3SKTQ2|Q;m!sO'U!#LD1[!#LD%SKVQ2|Q@!$Jr&KW!sO,!&5|$p!'s0%KXQ2}QAC!sO'YQESQEUQEVQEXQEYQEZQE[QE\QE]QE^Q!+?Q$!+??$EaQEcQEdQEeQEfQEgQEhQEiQEjQEkQ!+;v$!+;d$EnQEpQEqQEsQEtQEuQEvQEwQExQEzQ!+7h$!+7V$E}QF0QF1QF3QF4QF5QF6QF7QF8QF:Q!+3Z$!+3H&!|i:!$Jr[!2ssHKP!$Jro!2sT+Q9!3Q-,!$JrN!5u-'!$Jr4!5u--!$Jr'Z!$Jr~!$Jr~!$JrW!'eD1KQO1SKZp!#[,$!#lk%4!~2$Z!$Jg=!#Y,&!#wt$[!sy+!$Jg$!sp/!'e=8K<O1SK!sw%2!#mM%4f0O!'e-+K[QCdQK<QK@O2SK]!'`3,23QK[!'`'$!#4#%!#RN+KAQ!#Vr/!'8J%2QK!#N_1!s@&!#Vj;8!#5A'!$Ig$SK!2h?$QK_!#Re3!sI&!#Vj;9!sr+!$I&$SK!'V+%K!'V+4K!$IM2!#Vj-:!so+!&Qp,!sb';Q!s<'!#Vj7;!sb+!%\,%Kc!#Vj/!%\C&!s\$!#Z|&1!';IM!#5WM!#OM'!#S#+!#OM0LO!#OM,@sO2Q?y!#OM6!#S1+!#OM,!,u'$CQ@!$Gq:!#S1+!#OM,!'wC$8Q@!$Gq:!#S/4CZ!#O>7O!sO5[!sA&!+I5,QF!&1[$uQ!$Gq-R!v/5!s>$S!v//J9O2QD8!$Gq6S!v/7!,Sz$CQD;!v/5!s\$T!v/7!'Ys$8QGG!$Gq9U!u^4DC!$Gq7V!sO5!2CB&!+G^,QGL!yb$OQ!#Yy-!$E{+!#]i0ZO!$Gq6!$Ea&O2QJn!#Z06!$F&+!$Gb6!$Eh&SK!/8j%Kd!~K4!sP1!$Qy0!+P=%Jo!#ZB9!$F-&!#^25!$F1&!#ZB7]O!#^2;^!u%+e!s8,O!#ZB3!sM'!sb0_!s;-!$GJa7}!'[m$!$G%$!%Xf&E0!49H4Kf!#Vs+!$EuC!$E2~!$@T$@Q5?Q!$D|,SKg!#X6C!$Cj~!$Cj/9a!$Cj$!$C\o!$C/f!#DGC?QDe!#Y82!$B`+SKh!$Bc~!$BcS!$BI-1WQ!$B5+SKiQ!$Av-K>Q!$Al,K0QK1QK!$@c&8QK3O3Q!$@4<SKj!sA;!#YuW!$@7;!$@,2cO!$@,4!s0$3!s0&!$@,$a!$@,,{p!%xY&j!$@,$_!$@,~!$@,~!$@,~!$@,'!#E_&!#G7$kp!#Gv5k!'W^3K\QK]!$@,'!#Gz%!$@,$!s3$QKOQF@Q!'QX$!$9`;!$6,5!$7Y<4O!$7Y+lp!$A{5l!$7Y/!t5-3!sn05!t5A5!t5-m!sd$!t5+3!t5$m!t5+!$8f36p!$8#'!$8f04!t106!tP/!$8f27!sH$!sS,7!sS&SKn!$8f%5!#WK/KRQKSQKTQKUQKVQKWQKXQ!#UT~!#UTz!s%/!$8f~!$8f~!$8fx:qO3SKo!$8f~!$8fN!zK$p!#^%0!#8kc!$8f1!+_b33!s<+4!s0&f7!+_V62VO=SK!#7B$!$8i~!$8i~!$8iD!~S~!~S~!~S+Q!$8i~!$8i%:s!$8i\!{H$r!#jZ9Z!#jZ$6O2SK!#>6$!$8l~!$8l~!$8l9t!z%<!%hp-;!#:6'!'I{&!#w[$u!$9>:=!sW+!131$SKw!#3J0!#iP1!+]Z'Kx!#k%+?[!sZ'SKy!sW,!&xP$p+01QO3SKzQ2}QC!56S%SK{!$7n/>!tV+!%hq;?!sI+!%hq0K!%hq-K!%hq6K!%hqA@!t$+!%hq%L!%hq%L!%hq4K!%hqAA!sr'L!#SN%L!th$8QL!%hq4L!#Tl6!so'B!so+!%hq7L!%hq>C!sb+!%h[%L!%hq/L!%hq8D!s\&!sC+2!+:w/!uC$5!#Y-2!+:z,WQJ5O2QIX!%'a,L6!#Xz+!%fb'L7!%'h0!7#w%J!7#w0SL8!#Xn+!%g-'L!+A^0K!3Bs%K!3Bs1L:!#Xt+!$7,'L;!#Xw5!$6g+!%+&+L<!#Xz+!sF'SL=!#X}5J!sd+!s5'!sk,!-^T,!sM'SL!+?00K!s>+!+?00!#bf&SLA!$8:2!+[>/J7O2QIZ!w7/B!w7,!%gF'L!-^T0J!-6@%J!-6@1L!/Q],!%gj'L!-^T0K!&d6%K!&d61LF!w7,!$7N'LG!$8L5!$70+!w7-H!w7,!&{N'LI!$8R5!%'b'!s5+!sk,J!t3,!&{W'LK!se0!&{-'L!#aS$CQGEQGFQGHQGIQGJQGKQGMQGNQGPQ!+;C$!+;1%~!#@s+!sh&M!#h42[!wa0;O2QJ:!wa/N!#h7+!%dp'LO!wa1!%gQ%J!%gQ0SLP!#h=+!%e<'L!5fG0K!-kh%K!-kh1LR!#hC+!$7o'LS!$8m5^!wa7T!#hX+!sF'SLU!$8s5!4D{&!s5,!sk,V!t3,!sM'SLW!se0!3f7&SLX!$8y~!$8y~!$8y=o!$8y~!$8y0o!$8y~!$8yu5O2SLY!$8y4LY!$8y~!$8y;bO!$8y6!s<$3!s0&!%^x,zp!%^s-!+6X$>!|:%!$8y~!$8y~!$8ynL!#M9~!#M9~!#M9m!$8yP:s!$8y$L[!$8y]!'n9%!$8y;Z!&74'SL!''P~!''P~!''P=!$8|88!#G<']!$8|/L!+2#+fO!$8|:!06''L^!#J`&!s>'!$8|$6!#kR/SL_!$8t+!#MP+XO3SL`Q2|Q=!#lD%SLa!#MH1[!#MH&LbQ2|QC5!sO'!'J},!+`,$p!'KN%LdQ2}QEW!sO'eQGvQGwQGxQGyQGzQG{QG|QG}QG~QH!&||$!&|Y$0QH3QH4QH5QH6QH7QH8QH9QH:QH;QH<Q!'kb$!'kP$H?QH@QHAQHBQHCQHDQHEQHGQHHQ!'hA1HJQHKQHLQHMQHNQHOQHPQHQQHRQHTQ!'di$!'dW&!|d:!$8t[!3EbHL[!$8to!3EC+Q:u!yc+!$8tO\O!$8t;!5Q%-!$8t'\!$8t~!$8t~!$8tfL]O1SLfp!#[8$!#lw%6!~&$f!$8t>!'3&%C_O2SLg!sy+!$8t$6O2SLh!ss+!$8w9nO1SL!6:}$2!#m^%6!$8w/LgQCdQKnQKtO2SLj!$8w-5QLg!$8w$!#3z%!#X559!#4T'kQ!#X5-L!'6K$O2Q1V!s3,!#X5-!s;&!#X5;:!t$+!++8%L!%NP%L!%NP4!sI&!#X52!#\E%SL!%NB%L!%NB4!#\h&!#W{7<!tQ+!+';%!#W{1o!sb2KwQKv!#Wa-!#]=%!vP$VQK!%\2+!$8eL!#5HL!#OZ'!#SO+p!#OZ2!'yr/CUO2Q@!$8h,SLq!#OZ+!#SY+r!'OC0!-hO%C!-hO0SLs!#OZ+!#SY+!,[X0!'P#$8QC!/8&1Lu!#OZ+!#SW+!,/l-!,0C/Lw!#OK+!#SA+!,[I,Ax!sD&!'y`-LyQI?!sD$!'Yo'!xT$!'y`'Lz!$9-2!'y`/D>O2QGG!vM/{!$91+!'y`'L|!$940A!vM%DA!vM2}!$97+!'y`'L~!%Z,0!38e%D!38e1M!$9=,!'y`'M!3':,GQ!vM/M2!$9C+!'yQ'M3!sU-R!sD&!'y?-M4QI[Q10QI\Q!#[3-!$84'M!#_D3\O!#_D-pO2QJ!+$h-M!#_D,!%Vz'M!#_D1!+4\%J!+4\0SM!#_D,!%WF'M!#_D1e!vM%Ke!vM2!#_D,!$8?'M!#_D6!$7y+!v\-!#_D,!sF'SM!#_D6`O!#_D/`!vk/!#_D,!sM'SM!#_D0!7ab&SM!#_D$!$9IQ!$8hq!$7o~!$7oR:q!$7o<!$5b~!$5bX!$5K2p!$5K/!$4r~!$4r=eO!$4r4!s:$3!s0&!$4r$c!$4r,}p+!1yR%l!$4r$aOESM!#Bf$!$4u~!$4u~!$4u~3!#A]'C_O2SMBp!#Cw4MB!$4u3LiQLj!$4u+!/+}%!$4u$nQ1WQLZ!$4u:!$3?36O!$3?'M!$6:$O!$6D/MC!$3?+!$2SF1JO2SMDQ7Lp!$2S~!$2S~!$2S~!$2S~!$2S~!$2SJ5SO3SME!$2S~!$2SM!zK%F!#[j,!s+A!$2SIQ!$1`~!$1`~!$1`~!$1`~!$1`~!$1`Z!6pc+!$1`N60!#c70Q!$1C~!$1C~!$1C?MGQ2{QM!%>\%!up%MD!&rc>!}`%!,G%%MI!}h1!#c78!0R[+!#c4,:!#c4&4a!sh1!#c1&!$tV+W!-=:/`!#U9'KxQKyQKzQ!$185!tu%!'f8&!$187!sI%K!#X%/M!3':&Q1V!s3,!#X%-!s;&!$18?!t$%!'ej$SM!+#U%M!%e}$!#X%-!sI&!$18?!sr%!-=W$SM!'[b%M!'[b4!sI&!#Lg/8!+uu$!#X%1!s<'!$0~;!tA%!,iz$QMP!#XC-!s<'!s\%9g!s4+L5QL6QL7QL8QL9QL:QL;QL<QL=QL>Q!$,B$!$,0$LAQLBQLCQLDQLEQLFQLGQLHQLIQLJQ!$%[$!$%IRLMQLNQLOQLPQLQQLRQLSQLTQLUQLVQ!#}t$!#}b~!#}b~!#}b>ME!#}b~!#}b/!#>i'!t1+!#}b~!#}bd!{'%Q!#}b4MQ!#}b~!#}bgZ!#}b~!#}b~!#}b~!#}b-MR!#}b~!#}b~!#}b~!#}b>5T!'c?&LO2SMSO3SMT!#}m\6!so%!#}m3Q!#}Z~!#}Z~!#}Z?!&\leM!/2a+!w'9Q1CQ1X!vt$!&\l'M!+`%$!#~z4!#53$V!#~z/MV!sc$O!#~z6L^QL_QL`QLaQLbQLcQLdQ!#}3~!#}3~!#}3g!3Y,HMT!#}34!3Xc]!3XY+Q5|!wt+Q!3X7K\!83H$!#}'6!3X1%!#}'~!#}'~!#}'a33Q7!#H=&W!|B-MQMVO1SMXp!#`=5X!#}6=M!,GS-M!+#T$7Q!#}&,19f0QMW!sg1!#}1&MDO1SMZ!s\:!#`4&!s\%f0QMYQCdQMDQMGO2SM!&Za+MYp+025!u-+5!u-$Y!#`v+2~QMV!#LR1MH!#L@0!+5]&QMI!#L81H!#L8@:!#3o'!&Zp$SM!5_z$QM]!#L84\!#L8@;!sr+!%8B%M!&ZY%M!&ZY4!sI&!#}M<!so%!&ZY7M`!#LJ==!sb+!'ds$QMa!#LJ/a!#LJ-M!%gH+2~!yt,b!w/,7!-f>,M!sQ$V!sN,c!#ur-dQ34!sA,e!w80McO2SMf!vv$c!vv0SMgQ37!s^,h!v|0Mc!v_&c!#ug1iQ3:!s[,j!v%,M!'@--SMkQ3;!sN,!3Fh,McQ7L!sN,m!s_$!s=$!#8VOLpQLqQLrQLsQLtQLuQLvQLwQLxQ!#}D1LzQL{QL|QL}QL~QM0QM1QM2QM3Q!#zG1M5QM6QM7QM8QM9QM:QM;QM<QM=QM>Q!#vr$!#v`X!&P`,!%0J~!%0JIMS!%0J1!#PxC!#wV~!#wV/5S!%0G~!%0G]!&LPh!#GK$2?O2!&LX~!&LXq!%0s-7L!%0s,!#zK/MF!%0p87Q!&Jo0!#9T'!&J3~!&J3@Q!#z%~!#z%~!#z%~!#z%'!#>1&!#@'$n!#@j6n!#@&'!#z%&MZQM!&I#+MD!#EU$1QD}!s3%QMRQMUQ2{!#8b&!#:>%!#P>$oQ2}QMf!xZ/QMbQMdQMeQMgQMhQMiQMjQMkQMlQ!#9'0!z|,!&I#~!&I#T!#6d$!&I#~!&I#'MS!#^|?!&I#j7L!&I#-Mo!&I#~!&I#?n2!7-%$!7-72012T!sF~!sF~!sF~!sF~!sF;!+'0,3p+01\!'8K$!6xv;!2Qv43l!sW3!8V-$!+&z/ZQ1MQ3!2KD%!s`'7P!s`37Q!t&17R!sH4S!t&67UO3!t:0!6vt$!6~85!uc1]!uc%[!t-+!6rq1!uc6n!sW33!5Ps4[!uc$n!uc2[!s`37\!uc2]!sH4^!t&67`!uc/!6po'!uc2Q!6n`-!uG$^!uc%!6=f;!uc+7eQ7hQ7qQ!6h<~!6h<~!6h<]!513~!513~!513~!513~Q8!'U02!#HqJ8@!3Ka-!$^2-!50j~!50jif:!4Ft1!}3+!50b~!50b:Q!6Y7~!6Y7~!6Y7~!6Y7~!6Y7s!'Ek\CQ=g!$gWh18f0f1O2Q?~!$gN?Q!6U#~!6U#~!6U#D!v4$!+Hb15t!#<d25!3Ly4\Q1MQ5t!#>p08_!s`38`!#>p08a!sH4b!t&68d!#>p-!6Pq'!#>p2!s}+6xp!6G^16!5c74]Q1MQ6x!u%2i!s`38!5mg18k!sH4l!t&68n!u%/!6Jw'!u%0Q!6HY:1AO2SM!5kO39iO!+GR$gaSMq!/a#3!5bG$p+01_!7CL$Zf0O1!#kd%!/h84^Q1MQMp!uv19j!tC4!6OD19l!sH4!#GT4^Q9o!uv/!5nD'!uv1!sY/!5f04!;J?&!tJ-!,Q-$!tJ+_Q9u!tl2v!sH4w!t969y!tl/!5hY'!tl-Q!5f+$!sI'!5064!tl+!wP6!5$%$!u>%!wP$[!wP8!u$$:!zj$!50O-:y!uJ1:z!sH4!2{04`Q:}!uJ/!53='!uJ/!sy+;2p!5&b1;3!sH24!sH45!tC4aQ;7!tC/!5,_'!tC+Q!5&{,<?p!4HS1<!7L<$<NQ;>Q;D!s/$?Q;CQ7eQ;AQ;B!2o<%;@!--D%CO!/hN&eO1Q2:fCO1O3SMr!2o<+Mr!5fG/1!2o<,MrO1SMsp!4C[4MsQ25!sF$!vH&;=O2SMtf?!2o<2!5+D69!tb5!sl'!#=T/!4Z~~!4Z~~!4Z~3!s%5!2]}~!2]}~!2]}~!2]};8S!#JQ/SMu!#JTF>r!#JI'SMv!tf+!2^<~!2^<X=d!2^2+>!5zN$!2^'~!2^'6H!$?I7H!}V%f!%5~$!,Q+&!4h]$_!4h_$!4hU,!2^'~!2^'~!2^'A:!#4c$!#4F~!#4F~!#4F5!s%&!#JqT!|T/!,IuV8!0wX$Mw!$4z$>!5L$$!2]y<!z0/!2]y~!2]y~!2]yDMt!2]yA<A!#>F3B!#?A3bQ<!7c\/!4bN'!#?A+!sw,G!#=%2<H!sw4cQ<J!sw/!4]0'!sw&Q!4Z=,=np!3u01=o!#@8&<PQ!4Tt6Q!4To'!4TR$<YQ!4SY&!4Rx4!4'b~!4'b~!4'b%!#>G~!#>G~!#>G~!#>GW>t!#>G1x!#>GF?z!#>G,y!#>G~!#>Ga>w!#>G+?|!#>G~!#>G,Q!48/~!48/~!48/~!48/~!48/~!48/6!{Y/!#=LV>y!#=L$z!#=L$?}!#=L;Q!46T~!46T~!46T_!#;g&dQ=q!#;w-!43r'!#;w&!sS/eQ=u!sS/!4-i'!sS$Q!4'v$!sC'fQ>{!0>h5!3K[$Q>0!#SX+iO!4|m%M{!%Ry%gfC!{l0!3]?~!3]?~!3]?,!$^/>!$?o?cQ3aQ8!$YEB!{o%!t:$8f0Q8XO2!{K%f!%?w&LO1O1SM!$9;$!$]F~!$]F~!$]F818Q>1QM{!-SP2!3cf~!3cf~!3cfb!-[MP8S!%c=$M}Q!-[Bi!~'%!&&M%!-[B>j!#`x&2LO1fcO3SN!$aB%!s+$!z^~!z^~!z^819QM!05%$Q>2!zf?2!-[8+!0Of$0O2SN1!$@1-N1O!-[88!-nJ$!sW$!&+9$SN3O!%$?1!%bf%!3R?,BO3SN4Q2|Q6!,C<%SN5!sO,!42$$p!3R7%N6!tH,;X!$T4'N7!%#x&!x<$0!tV+!2W\$!%#x0!sI$1!sI+9Q!$Z^-N!'nz&Q1V!s3,!$Zf-!s;&!$Zf6!t$$2!t$+!1Cb%N!&c;%N!6Iq0Q37Q!sI&!$Zf6!sr$3!sr+!&Mi$SN!+Un%N=!$Zf3!sI&!$Zf3!so$4!so+!0pE$!$Zf1!s<'!$Zf2!sb$5!sb+!'#-%N?!$Zf-!s<'!s\26!s\&!sC+!,sm~!,smm!$OeD1!-MY~!-MY~!-MYG8!}F$@!%$w~!%$w/N@!$Hy@!-MY~!-MYm!|/%A!-MY4NA!-MY~!-MYOTO!-MY6T!-MY,T!-MY1lp+0!#6{$!'_U+hp+02DOGSN!#;0$!%%Q~!%%Q~!%%QhNC!#60+!#<P&1XO3eQ!0,N1!#Jb~!#Jb~!#JbI!#4+9!,8QPS!#D&IQ!%D$-M~!#Cg0!#K8-p!$$b$SN!%1<-!%D;~!%D;~!%D;2N!5~c&!#K@$1!$1\-Op!3Ev&0O2SNF!%$I/N!-+#'2SNGf@!%$L1!3Pe~!3Pe~!3Peb!#e39!#|#HM!1uMg!#rD&19Q8!+UQ,!-=>A!3QD%SN!z>%!%#f~!%#f~!%#fF10QNG!3}|&!8ds%N!04l+!-=D,!%~71NFO1SNJp!3NE4NJ!%$#>!#7y%!/vK5!sm/!%~1-SNK!%$%%>~!sY$!#]$&hQCbO!/v-/45!$g{$NL!/v-+iO1!#9-~!#9-~!#9-7!-<d$!#7#~!#7#~!#7#>O2SNM!/v1-g!ye$L!1Ev%Q2~!#6h&!#Q64!3R3$0O2SNN!#Q60!0fz&Q1V!s3,!#Q6/!%PH&!#Q68!1$h$!t$$!0g1%NP!#Q6%!0;,0Q37Q!sI&!#Q62!#UF%SNQ!#P|%Q!#P|41!#P@1!#P|,!/H%$!tQ$R!#AH+!#P|,R!sb2N3QN2!#Pb/!#PE+1VQ!#Tt&!&'3O!%{k'!0>?'N!0gl39O!%{k,BzO2Q@P!w3,SNT!%{k+!-^C'NU!w@&I{Q1CQB!:6N1N!2}H,!-^1'NW!w$0C!/z$%C!0ZS1NX!%{c+!-^-'NY!vF,A!1ff/NZ!%{T+!-]y'N!0g~,A!/%@&!3{k-N\QCy!sD$F!vE0!0=}'N]!&[?2!/0Z,[QC:O2Q@!/+g-N^!vE,!-^8'N!:'%0!0>/$CQC=!&&Y0N!67~,!-^-'N!67~0!-^-$8QC!,IR0SN!67~,!-^-'N!67~,A!&&Y/N!67o,!-]y'N!3KX,AU!sD&!/0Z-NfQC~!sD$XQ!#?lO!%B6L!%/b3Q1!s%F!/l<~!/l<7!/kC~!/kCR8!/kC~!/kC~!/kCiD!8Dw3!-47~!-47{!/jq670!/jqGDt!/ji~!/jitWO!-3_4W!-3_/!sH$3!s>'Pp+02U!-3_/op+01Zp!1Qg&gp+02G!&+=$SOJSNg!xH$!%1:~!%1:~!%1:~3!#Bg'!#H=$h!#I}6h!/jl6M{O1SNiQCdQM{QNE!-3b,!#J9%O1SNjQD}!s6%QNC!&+P+!tP&Nip!4Lx4NiQN!4J5%!-,=1!#D|&!4TU'!$$l$!$$WJ=O2SNk!$$W~!$$W~!$$W~Q3aQ!4ho'!$$WI>y!$$W&Q!$$I~!$$I~!$$IENk!$$I~!$$I~!$$I~!$$ID>t!$$I$Nl!$$Ik!}u$!&Rt$!$$I9Q!$$2~!$$2~!$$2EN!&VG%!$$2Q!vS$!-e]&!#q+$n!$$2?!sW$!&UI$SN!'?b1QN4QN5QN6Q!$#<6!s`$!&L?$!$#<:!sI$r!#U+0!5F;&Q1V!s3,!#U+/!/Yj&!$#<>!t$$!4RL$SNt!#U+%t!#Q7/Q37Q!sI&!$#<@!sr$!&YK%N!2]S%Nv!#U>4!&YK9!so$4!so+w!wC&!#U>0w!sb2!$#<3!sb$!,7a%Nx!#UX/!,zG&!$#<5=O!$#<~!$#<~!$#<~!$#<~!$#<c>sO3SNy!$#<~!$#<0y!$#<~!$#<~!$#<0!|/$z!$#<5z!$#<~!$#<:Q!#~1~!#~1~!#~1p{!#4}+!#:O&!#~1~!#~1~!#~1~!#~1F!52O+!#~1NNm!#AO0!#mu~!#mu~!#mu?SN!&A:&!#Hm$1!#}v8=O2SN}!#}v0!'Ji'2SN~!#}v~!#}v~!#}v~!#}v/!$cVGNl!#}vgz!#}v'>y!wk+!$Zv8!#}d~!#}d~!#}dQ~Q!#}VH}O1SO0!#ZW5O0!#}V=!#7F&C_O2Q!#}/<!/:v$L!#Ha$!#}6%NLQ!#x,9L!#x,'!'TM&!#x,8=O!+-+-WQ33Q!#q]%!#J#$!s3+!#J#-!s;&!#x,@!t$$!$M:%!$]}$CQO!3KS0Q37Q!#GN&!#x,2!#MA$SO!0kq%O4!#Im4n!#I11!#x,3!tQ$5!#;D+!#Im+!s<'!#x,+pQNo!#IS/!&|r&!#<2$q!s4+!#x,LNSQNTQNUQNVQNWQNXQNYQNZQN[Q!#u81N]QN^QN_QN`QNaQNbQNcQNdQNeQ!#r;~!#r;~!#r;~!#r;~!#r;H>s!0^X~!0^X~!0^XqMS!0^P~!0^P~!0^P1!#rF7=!0^9N!#6q$!#rN~!#rN^Q!#q2~!#q2~!#q2~!#q2+}!#<r+SO6!#=Y66!#q26NkO1SO7QCdQNkQN|!#q2,!#=m%O1SO8QD}!s6%QN{!#q23O7p!#q24O7QO!7_>%!#q2/!9|m:!%q\,!sFC!%rDL0!%sLv1!sF6i333NW!xm$33i343NW!wl$34i352F!s2%5i362A!x2$36i373VSZpB0137i383INF!s3$8f1f0O2!u~-1!u?%!tT'i392cf!sR$9!sR712v!t`$:2_H!sL$:i3;3VFK!s3$;!sY+1!t,;<3FKA!sS$<!sSE=3FKR!sS$=!sSE>3TOP!sS$>!sSE?3INB!sS$?!sSE@4FR32!sT$@!sTEA4AB47!sT$A!sTEB3AA!tW%B!sSEC3ALS!sS$C!sSED3ALO!sS$D!sSEE3A!uX&E!sS?2!sS$F3SHI!sS$Fi3G3F!ud&G!t5EH2F!s2$3H!sREI3S!t#&I!sSEJ2S!t#%J!sREK3F!ub&K!sSEL3S!sS&L!sSEM2DJ!sR$M!sR'1!sR<N2A!x9%N!s~EO2F8!sR$O!sREP3AFr!sS$P!x8B0i3Q2N!tS%Qi3R2N!~1%!9;2%i3S2HW!s8$Si3T2S1!s2$Ti3U3AO!~O%U!sQ$vi3V1!sP%Vi3W1!#3r$Wo").
Qed.

  (** fr9 rides through a library call's preservation over V's window *)
  Lemma fr9_presVA : forall F (m m' : mem) hw pe pb b22 b24, actx_okA F -> ac_s1 F = ac_sp F ->
    presFA AI F (winVA F) m m' -> fr9 F m hw pe pb b22 b24 -> fr9 F m' hw pe pb b22 b24.
  Proof.
    intros F m m' hw pe pb b22 b24 AOK S1 PR H. eapply fr9_keep; [exact AOK| exact S1| | exact H].
    intros x Hx R. apply (PR x Hx).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA F (actx_okA_site F AOK)) as VB.
    destruct (Z_lt_le_dec x (ac_s1 F + 504)) as [L1|L1]; [|destruct (Z_lt_le_dec x (ac_s1 F + 512)) as [L2|L2]].
    1: { destruct (Z.eq_dec x (SHO (ac_s1 F + 504))) as [E|E].
         - apply (FA.aclient_shadow_stk AI F (winVA F) (ac_s1 F + 504) 8 x); try lia;
             [intros y Hy; unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia| rewrite L9.nshz8 by lia; lia].
         - apply fr9_client; try assumption; [intros a Ha; left; exact Ha| lia]. }
    - left. split; [lia| unfold winVA; lia].
    - destruct (Z.eq_dec x (SHO (ac_s1 F + 504))) as [E|E].
      + exfalso. rewrite L9.sho8 in E by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in E.
        clear - E L1 SHI S47. Z.div_mod_to_equations. lia.
      + apply fr9_client; try assumption; [intros a Ha; left; exact Ha| lia].
  Qed.
End Core9.

(* ===================================================================== *)
(** ** small model / word facts                                          *)
(* ===================================================================== *)
Module KS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.
Module M9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_model.
Module LRD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.
Module KM2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.
Module DFU := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.
Module L9A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.A9_lem.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module AU2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.

(** the slot words one by one *)
Lemma slots9b : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 184) [C8 (wz (ac_fr F + 176))] /\ rw_cells psegs m (ac_s1 F + 192) [C8 (wz (ac_fr F + 192))].
Proof.
  intros rc F m PSL. destruct (slots9 F m PSL) as [R _].
  change [C8 (wz (ac_fr F + 176)); C8 (wz (ac_fr F + 192))] with ([C8 (wz (ac_fr F + 176))] ++ [C8 (wz (ac_fr F + 192))]) in R.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R. destruct R as [R1 R2].
  change (Z.of_nat (cells_size [C8 (wz (ac_fr F + 176))])) with 8 in R2. replace (ac_s1 F + 184 + 8) with (ac_s1 F + 192) in R2 by lia.
  split; [exact R1| exact R2].
Qed.

(** handle-table updates (my U_A09_proof.set_nthN_twice / nthN_set_nthN_same,    , over any element type) *)
Lemma set_nthN_twiceA : forall {A} n (l : list A) a b, set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof.
  intros A n l a b. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth.
  revert l. induction (N.to_nat n) as [|k IH]; intros [|x l]; cbn; try reflexivity. rewrite IH. reflexivity.
Qed.
Lemma nthN_set_nthN_sameA : forall {A} n (l : list A) v d, (N.to_nat n < length l)%nat -> nthN n (set_nthN n l v) d = v.
Proof.
  intros A n l v d H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth.
  revert l H. induction (N.to_nat n) as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity| apply IH; lia].
Qed.
(** a slot re-filed with its own entry is the same list *)
Lemma set_nthN_sameA : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> set_nthN n l (nthN n l d) = l.
Proof.
  intros A n l d H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth.
  revert l H. induction (N.to_nat n) as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity].
Qed.
Lemma sd_h_set_twiceA : forall (d : DS) slot e1 e2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e1))
    (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e1))) e2)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e2).
Proof. intros d slot e1 e2. destruct d. cbn. rewrite set_nthN_twiceA. reflexivity. Qed.
Lemma d_h_sd_hA : forall (d : DS) h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d h) = h.
Proof. intros d h. destruct d. reflexivity. Qed.
Lemma sd_h_same9 : forall (d : DS) slot e, (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d))%nat ->
  nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = e ->
  d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e).
Proof. intros d slot e L E. rewrite <- E, set_nthN_sameA by exact L. destruct d. reflexivity. Qed.

(** deflatePending's refusal leaves both outputs 0 *)
Lemma pend14_errA : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  rcv = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rcv p b E R. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb _); injection E as <- <- <-; unfold Z_STREAM_ERROR, Z_BUF_ERROR, Z_OK in R; discriminate R.
Qed.
Lemma pend14_cellA : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then wz 0 else wz p) = wz p /\ (if rcv =? Z_STREAM_ERROR then wz 0 else wz b) = wz b.
Proof.
  intros ds rcv p b E. destruct (Z.eqb_spec rcv Z_STREAM_ERROR) as [R|R]; [| split; reflexivity].
  destruct (pend14_errA ds rcv p b E R) as [-> ->]. split; reflexivity.
Qed.

(** an unpoisoned 4-byte local (shadow byte 4) is addressable for 4 bytes *)
Lemma shz4_ofA : forall (m : mem) P, 0 <= P -> P mod 8 = 0 ->
  rw_cells psegs m (SHO P) [C1 (Z_to_bv 8 4)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P 4.
Proof.
  intros m P H0 H8 C. exists 4. split; [right; split; [lia| Z.div_mod_to_equations; lia]|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes.
  assert (N1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P 4 = 1%nat).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 4 - 1) / 8 - P / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N1. cbn [Nat.pred repeat app]. destruct C as [[_ B] _]. exact B.
Qed.

(** fr9 across a step that keeps every frame address but pend360.i / pbits.i, and gives those two cells anew *)
Lemma fr9_keepPP : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24,
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_fr F + 176 <= x < ac_fr F + 180) -> ~ (ac_fr F + 192 <= x < ac_fr F + 196) ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  fr9 F m' hw pe' pb' b22 b24.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24) PE' PB'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
  assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_fr F + 176 <= x < ac_fr F + 180) /\ ~ (ac_fr F + 192 <= x < ac_fr F + 196)) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2). destruct (K x XB XR N1 N2) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split; [eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia| lia]|].
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| |];
      apply f9_rng_lin in R; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split; [eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| split; [right; right; left; lia| lia]]|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia))). }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia))). }
  split; [exact PE'|]. split; [exact PB'|].
  split; [eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng;
          split; [clear - Hx SF DB; lia| split; [do 6 right; left; lia| clear - Hx SF DB AFr' F47; Z.div_mod_to_equations; lia]]|].
  eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng;
    split; [clear - Hx SF DB; lia| split; [do 7 right; lia| clear - Hx SF DB AFr' F47; Z.div_mod_to_equations; lia]].
Qed.

(** fr9 across a step that keeps every frame address but pend360.i / pbits.i and their shadow bytes, and gives those four anew
    (au9_s4's stores) *)
Lemma fr9_keep4 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24 b22' b24',
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_fr F + 176 <= x < ac_fr F + 180) -> ~ (ac_fr F + 192 <= x < ac_fr F + 196) ->
     x <> SHO (ac_fr F) + 22 -> x <> SHO (ac_fr F) + 24 ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  rw_cells psegs m' (SHO (ac_fr F) + 22) [C1 b22'] -> rw_cells psegs m' (SHO (ac_fr F) + 24) [C1 b24'] ->
  fr9 F m' hw pe' pb' b22' b24'.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 b22' b24' AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24) PE' PB' C22' C24'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
  assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_fr F + 176 <= x < ac_fr F + 180) /\ ~ (ac_fr F + 192 <= x < ac_fr F + 196)
                          /\ x <> SHO (ac_fr F) + 22 /\ x <> SHO (ac_fr F) + 24) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2 & N3 & N4). destruct (K x XB XR N1 N2 N3 N4) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split.
  { eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia| lia| |];
      rewrite SF; clear - Hx SHI F0 F47; Z.div_mod_to_equations; lia. }
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| | | |];
      apply f9_rng_lin in R; rewrite ?SF; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split.
  { eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [right; right; left; lia| ]]. rewrite SF. clear - Hx DJ SHI F0 F47. Z.div_mod_to_equations. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia))). }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia))). }
  split; [exact PE'|]. split; [exact PB'|]. split; [exact C22'| exact C24'].
Qed.

(** a site's stack room below sp, from the arm's zero-shadow window (as AU_A21_proof) *)
Lemma stk9_shz0 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m : mem) n, actx_okA F ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ARM_STACK_A -> 0 < n <= ARM_STACK_A -> n mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) n.
Proof.
  intros rc F m n AOK H N1 N8. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
    [| | | | | exact H]; unfold ARM_STACK_A in *; lia.
Qed.

(** target_run's fake frame and all shadow lie below the stack floor ac_lo (the frame is a fake block, below ATOP) *)
Lemma fr9_lo : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F, actx_okA F ->
  ac_fr F + 1568 <= ac_lo F /\ 2^45 <= ac_lo F.
Proof.
  intros rc F AOK.
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
  destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
  cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK.
  assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
    by (apply AM.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
  assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
  destruct BK as [[B1 B2]|[B1 B2]]; split; lia.
Qed.

(** fr9 across a call that munches pend360.i, pbits.i and the stack below sp (deflatePending's munch), the two cells anew *)
Lemma fr9_munchPP : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24,
  actx_okA F -> ac_s1 F = ac_sp F ->
  munch [(ac_fr F + 176, ac_fr F + 176 + 4); (ac_fr F + 192, ac_fr F + 192 + 4); (ac_lo F, ac_sp F)] m m' -> wmono psegs m m' ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  fr9 F m' hw pe' pb' b22 b24.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 AOK S1 MU WM H PE' PB'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  destruct (fr9_lo F AOK) as [LF LS].
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
  assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
  { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
  eapply fr9_keepPP; [exact AOK| exact S1| | exact H| exact PE'| exact PB'].
  intros x Hx R N1 N2. apply (keep_of_munch9 _ m m' x MU WM Hx). cbn [outside].
  split; [lia| split; [lia| split; [| exact I]]].
  unfold fr9_rng in R. destruct R as [R|R].
  - apply f9_rng_lin in R. clear - R DJ EF ES S0 S47 F0 F47 LF LS S1. lia.
  - rewrite SH5, SF in R. clear - R DJ EF ES S0 S47 F0 F47 LF LS S1. lia.
Qed.

(** two frames make an arm frame (AU_A21_lib.arm_frame_mfA2 with any K1 + K2 <= 64) *)
Lemma arm_frame_mfA9 : forall (d d1 d4 : DS) K1 K2, KS.mfA K1 d d1 -> KS.mfA K2 d1 d4 -> 0 <= K1 -> 0 <= K2 -> K1 + K2 <= 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d4.
Proof.
  intros d d1 d4 K1 K2 A B H1 H2 H3. destruct A, B.
  constructor; try congruence;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** one frame makes an arm frame *)
Lemma arm_frame_mfA9s : forall (d d1 : DS) K, KS.mfA K d d1 -> 0 <= K <= 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d1.
Proof.
  intros d d1 K A HK. destruct A.
  constructor; try congruence;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX; try lia; try assumption.
Qed.

(** a word literal modulo 2^64 (AU_A13_proof.wz_mod64A,    ) *)
Lemma wz_mod64_9 : forall z, Z_to_bv 64 z = Z_to_bv 64 (z mod 2^64).
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Zmod_mod. reflexivity. Qed.

(** n with DEF_USED cleared stays a u64 (AU_A13_proof's N4R,    ) *)
Lemma land_not_used9 : forall n, 0 <= n < 2^64 -> 0 <= Z.land n (Z.lnot DEF_USED) < 2^64.
Proof.
  intros n HN. change (Z.lnot DEF_USED) with (-257).
  assert (E : Z.land n (-257) = Z.land n (-257) mod 2^64).
  { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
    rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. lia.
Qed.

(** a 4-byte chunk as a C4 word (my U_A09_proof.junk4_C4 / cb4_c4,    ) *)
Lemma junk4_C4A : forall bs : list byte, length bs = 4%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app].
  rewrite app_nil_r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as N.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_le_to_Z_le_val in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.le_val_range (map bv_unsigned bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply LinuxProcessSemantics.Common.AsanPlanSound2.Z_to_le_bytes_to_Z.
Qed.
Lemma cb4_c4A : forall (m : mem) A (bs : list byte), rw_cells psegs m A [CB 4 bs] -> rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4A bs L). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app].
  rewrite app_nil_r. reflexivity.
Qed.

(** an empty cell list (AU_A02_proof.rw_cells_nilA,    ) *)
Lemma rw_cells_nil9 : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof. intros m A HA. unfold rw_cells. repeat split; cbn; try lia; intros; cbn in *; lia. Qed.

(** a site's stack room from the arm's (AU_A13_proof.stk_room_subA,    ) *)
Lemma stk_room_sub9 {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall (m : word -> option byte) sp STK STK',
  0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** deflateInit2_'s failure-tail frees among the unwinder traces (AU_A13_proof.d2w_free_inA,    ) *)
Lemma d2w_free_in9 {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L, atraces_okA L ->
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
Proof.
  intros L H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
  repeat apply Forall_cons; try apply Forall_nil; cbv beta; apply (atraces_inA L _ H); unfold ATRACES_A;
    repeat (first [left; reflexivity| right]).
Qed.

(** the allocation-phase invariant at a model state with no new block and no own frame (AU_A02_proof.ax8A_entry with the
    cursor fact in place of arm_room,    ) *)
Lemma ax8A_entry9 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} librep hp AI glob_shzA F RNG (d : DS) s m c LA LBL errv,
  actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  AM.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c) (ac_sp F) [] 0 d s m c [] errv.
Proof.
  intros rc librep hp AI glob_shzA F RNG d s m c LA LBL errv AOK PC DI MO.
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A. cbn [app].
  split; [exact MO|].
  split; [apply rw_cells_nil9; unfold ARM_STACK_A in *; lia|].
  split; [cbn; lia|].
  split; [unfold ARM_STACK_A in *; lia|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_refl|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.mfA_refl; exact PC|].
  split; [exact DI|]. split; [reflexivity|].
  split; [exact LR| eapply AM.arena_chain_blocks_ofA; exact CH].
Qed.

(** fr9 across a step that keeps every frame address but the hn word and its shadow byte, the hn word anew (the walk's
    hn := 0, want_def's *hn = n) *)
Lemma fr9_keepH : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) pe pb b22 b24 hw',
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) -> x <> SHO (ac_s1 F + 504) ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) ->
  (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) <> None ->
   wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) <> None) ->
  pslotsA F m -> L9.f9 F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8 ->
  rw_cells psegs m (ac_fr F + 176) [C4 pe] -> rw_cells psegs m (ac_fr F + 192) [C4 pb] ->
  rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] -> rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24] ->
  rw_cells psegs m' (ac_s1 F + 504) [C8 hw'] -> fr9 F m' hw' pe pb b22 b24.
Proof.
  intros rc F m m' pe pb b22 b24 hw' AOK S1 K KS1 KS2 PSL F9 ZH WH PE PB C22 C24 HN'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
  assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
  { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) /\ x <> SHO (ac_s1 F + 504)) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2). destruct (K x XB XR N1 N2) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split.
  { eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia|].
    rewrite SH5. clear - Hx SHI ES S0 S47. lia. }
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| |];
      apply f9_rng_lin in R; rewrite ?SH5; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split; [exact HN'|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    replace x with (SHO (ac_s1 F + 504)) by lia. exact KS1. }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    replace x with (SHO (ac_s1 F + 504)) by lia. exact KS2. }
  split.
  { eapply RK; [exact PE|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [do 4 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  split.
  { eapply RK; [exact PB|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [do 5 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  split.
  { eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng. rewrite SF in Hx |- *.
    split; [clear - Hx EF F0 F47; lia| split; [do 6 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng. rewrite SF in Hx |- *.
  split; [clear - Hx EF F0 F47; lia| split; [do 7 right; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia.
Qed.

(** a re-filed slot keeps the model frame (mfA reads no handle) *)
Lemma mfA_sd_h9 : forall K (d d1 : DS) h, KS.mfA K d d1 -> KS.mfA K d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d1 h).
Proof. intros K d d1 h A. destruct A. destruct d1. constructor; cbn in *; assumption. Qed.

(** a word's / a sign-extended word's low 32 bits (my U_A09_proof.lit_i32 / sx32_lit32,    ) *)
Lemma lit_i32A : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia. Qed.
Lemma sx32_lit32A : forall p, bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite lit_i32A. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================== *)
(** ** the arm's stages, over the free librep / hp (the row file takes the instance) *)
(* ===================================================================== *)
Section Stages9.
  Context {rcT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the laws (sites/au/acct_post_r2's shapes = A_minvA's / A1_fkwA's Section hypotheses, word for word) *)
  Hypothesis LR_FRAME : ACP.lr_frame_lawA librep.
  Hypothesis LR_VM : ACP.lr_vm_lawA librep.
  Hypothesis GS_FRAME : ACP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : ACP.aci_file_factA AI.
  Hypothesis ACI_BUF : ACP.aci_buf_factA AI.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A
                                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL
                                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the accounting tail's rc-clamp entry (sites/au/acct_post_r2) *)
  Hypothesis acct_post_clamp_r2A : ACP.acct_post_clamp_r2A_stmt librep hp AI glob_shzA.

  (** STAGE X: +0xfa0 re-poisons pend360.i / pbits.i, reloads s5 and s6, and enters the tail's clamp with s4 = rcz *)
  Lemma au9X : forall F RNG (d d4 : DS) (m0 m : mem) s c rcz (b22 b24 : byte) (hw pe pb : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    0 <= rcz < 2^64 ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m c -> pslotsA F m -> L9.f9 F m ->
    rw_cells psegs m (ac_s1 F + 504) [C8 hw] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8 ->
    rw_cells psegs m (ac_fr F + 176) [C4 pe] -> rw_cells psegs m (ac_fr F + 192) [C4 pb] ->
    rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] -> rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24] ->
    presFA AI F (winArmA F) m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d d4 m0 s (Z.min rcz 2) s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) s5 s6 (wz (SHO (ac_fr F))) (wz 1) (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_XPOIS) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d d4 m0 m s c rcz b22 b24 hw pe pb ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP NOK NLE NSK RCZ MC PSL F9 HN ZH WH PE PB C22 C24 PRA DI AF FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    assert (AFr' := AFr). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
    destruct (slots9 F m PSL) as [_ SL368].
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & _ & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (W9.sh_apartA (ac_fr F) (ac_s1 F) 536 22 AFr F8 AS ltac:(lia)) as P22.
    pose proof (W9.sh_apartA (ac_fr F) (ac_s1 F) 536 24 AFr F8 AS ltac:(lia)) as P24.
    pose proof (W9.sh_apartA (ac_fr F) (ac_fr F) 1568 22 AFr F8 AFr ltac:(lia)) as Q22.
    pose proof (W9.sh_apartA (ac_fr F) (ac_fr F) 1568 24 AFr F8 AFr ltac:(lia)) as Q24.
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    rewrite ESB in C22, C24 |- *.
    (* ==== the walk: +0xfa0 .. +0x343c (au9_x) ==== *)
    eapply (W9.au9_x FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m b22 b24 (ac_fr F + 160));
      [ exact AFr | exact F8 | exact AS | exact MI | exact C22 | exact C24 | exact SL368
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | ].
    intros m' MU WM MI' C22' C24'.
    rewrite AU9_ACCT_clamp.
    (* ==== the shadow stores: the opened invariant and the arm-level preservation (A1_fkwA.minvo_bandA) ==== *)
    assert (FW : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                  Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                 (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                  Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25)]).
    { unfold FK.band_ivsA. rewrite ESB.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| right; split; lia]). }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG d4 s m m' c LA LBL errv _ AOKs MO MU WM MI' FW)
      as (MO' & PR').
    assert (KP : forall x, 0 <= x < 2^64 ->
                 (x < Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22
                  \/ Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23 <= x) ->
                 (x < Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24
                  \/ Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25 <= x) ->
                 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
                 /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None ->
                     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)).
    { intros x Hx H1 H2. apply (keep_of_munch9 _ m m' x MU WM Hx). cbn [outside]. split; [lia| split; [lia| exact I]]. }
    (* ==== the tail: the rc clamp at +0x35e4 (acct_post_clamp_r2A) ==== *)
    apply (acct_post_clamp_r2A LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG 9%N d d4 m0 m' s c rcz
             ra t0 t1 t2 s0 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 9) t3 t4 t5 t6 FR fc RCZ).
    unfold ACP.acct_preA.
    split; [exact AOK|]. split; [exact S1|]. split; [exact TOP|]. split; [exact FP|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
    split; [apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m' c)); exists LA, LBL, errv; exact MO'|].
    split.
    { eapply pslots9_keep; [lia| lia| | exact PSL]. intros x Hx. apply KP; lia. }
    split.
    { eapply (L9.pscr9_join F m' hw pe pb); try lia.
      - eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. unfold L9.f9_rng in R.
        rewrite !L9.sho8 in R by lia. apply KP; [exact Hx| |];
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
          clear - R DJ S32 F32 S0 S47 F0 F47 SHI AFr'; Z.div_mod_to_equations; lia.
      - eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
        eapply bytes_at_transport; [exact ZH| exact MU|]. rewrite repeat_length. rewrite L9.nshz8n by lia. cbn.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - DJ S32 F32 S0 S47 F0 F47. Z.div_mod_to_equations. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *. eapply wr_at_transport; [exact WH| exact WM].
      - eapply rw_cells_transport; [exact PE| exact MU| exact WM| cbn; lia].
      - eapply rw_cells_transport; [exact PB| exact MU| exact WM| cbn; lia].
      - rewrite ESB. exact C22'.
      - rewrite ESB. exact C24'. }
    split; [exact (FA.presFA_trans AI F (winArmA F) m0 m m' PRA PR')|].
    split; [exact DI|]. split; [exact AF| exact FRM].
  Qed.

  (** the arm's continuation after its model op returns (p = (rc, d4)): the accounting tail's walk to the join *)
  Definition QA9 (F : actxA) (RNG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (m0 : mem) (s0 : word)
      : Z * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
      (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
                   /\ arm_postA librep hp AI glob_shzA F 9 d m0 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                        (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 9) (fst p) (snd p)) s' RNG' ms'') ms'.

  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.

  (** STAGE N: +0xf74 (back from the second deflatePending): the note's arguments, dsl_note, snez, then stage X *)
  Lemma au9N : forall F RNG0 RNG (d dp : DS) (m0 m : mem) s c (pv pend pbits bits value rc K : Z) (hw : word)
      (x1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dp s m c ->
    fr9 F m hw (wz pend) (wz pbits) (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dp -> KS.mfA K d dp -> 0 <= K <= 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA bits value rc pend pbits))
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc)) dp) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz bits) (wz value) (wz rc) (wz (ac_fr F + 192)) (wz (SHO (ac_fr F))) (wz (ac_fr F + 176))
              (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_PEND2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dp m0 m s c pv pend pbits bits value rc K hw x1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC FR9 PRA DI MF KR FRM BR VR RCR PDR PBR.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF23 & ATR).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    pose proof (KS.mfa_out_bytes _ _ _ MF) as OB. pose proof (KS.mfa_pc _ _ _ MF) as PCB. pose proof (KS.mfa_fe _ _ _ MF) as FEE.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in ROB.
    set (line := M9.dprime_lineA bits value rc pend pbits).
    pose proof (M9.dprime_lineA_len bits value rc pend pbits) as LL. fold line in LL.
    (* ==== +0xf74: pend, pbits, the format, dsl_note's arguments (au9_s9) ==== *)
    eapply FA.implMDA_walk.
    { intros P HP. eapply (W9.au9_s9 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) P RNG m pend pbits (wz bits) (wz value) (wz rc));
        [ exact AFr | exact PDR | exact PBR | exact PE | exact PB
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
        | exact HP ]. }
    (* ==== the note (note_siteA_r2) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    { eapply (note_siteA_r2 F RNG dp s m c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits line
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i value;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rc; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u pend;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i pbits]
                W9.AU9_FMT (ac_sp F) []).
      - exact AOKs.
      - exact FP.
      - exact MC.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - exact M9.fmt_static_dprimeA.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
        split; [split; [exact BR| apply lit_i32A]|]. split; [split; [exact VR| apply lit_i32A]|].
        split; [split; [exact RCR| apply lit_i32A]|].
        split; [split; [exact PDR| rewrite sx32_lit32A; apply Z.mod_small; exact PDR]|].
        split; [split; [exact PBR| apply sx32_lit32A]| exact I].
      - apply M9.dprime_lineA_renders; assumption.
      - apply M9.fp_calls_dprimeA.
      - exact LL.
      - apply M9.dprime_lineA_bytes.
      - lia.
      - exact FRM. }
    cbv beta. intros [[] d4] st3 RNG3 ms3 [FPK3 PO3].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO3.
    destruct PO3 as (r0 & r1 & r2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r3 & r4 & r5 & r6 & FR3 & fc3 & m3
                     & -> & FRM3 & Ed3 & MC3 & PR3 & MU3 & WM3 & KP3).
    cbn [snd] in Ed3. subst d4. cbn [snd] in MC3.
    (* ==== ret (rc_okZ rc) ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold QA9. cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_NOTE) by (unfold W9.AU9_RET_NOTE; cbn; lia).
    (* ==== +0xf98: snez s4,s5 ; li s8,1 (au9_s10), then stage X ==== *)
    eapply (W9.au9_s10 FR3 fc3).
    rewrite (M9.snez_rcA rc RCR).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc) with (Z.min (if rc =? 0 then 0 else 1) 2)
      by (rewrite <- M9.rc_ok9A; destruct (rc =? 0); reflexivity).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG3 RNG3 _ st3 m3 _ AOKs MC3 FPK3 FP) as FP3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG3
             (ACP.acct_goalA librep hp AI glob_shzA F RNG3 9 d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true line dp) m0 st3
                (Z.min (if rc =? 0 then 0 else 1) 2) s0)).
    2: { intros ms'' H''. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK FPK3)| exact H'']. }
    pose proof (fr9_presVA AI F m m3 _ _ _ _ _ AOK S1 PR3 FR9) as (PSL3 & F93 & HN3 & ZH3 & WH3 & PE3 & PB3 & C223 & C243).
    eapply (au9X F RNG3 d _ m0 m3 st3 _ (if rc =? 0 then 0 else 1)); try eassumption.
    - destruct (rc =? 0); lia.
    - eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR3].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [lia| lia| exact DI].
    - eapply (arm_frame_mfA9 d dp _ K 1); [exact MF| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; lia| lia| lia| lia].
  Qed.

  Hypothesis deflatePrime_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.deflatePrime_siteO_r2_stmt librep hp AI glob_shzA.
  Hypothesis deflatePending_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt librep hp AI glob_shzA.
  (** ed.2 (                  ):          's FKSHW, word for word (Sp/A1_callA; as Sp/A_fkbandA's Section hypothesis): the
      fake region's shadow is writable under the heap. deflatePending_siteO_r2 ed.2 asks the locals band's writable shadow at
      both calls; Sp/A_fkbandA.fkband_actxA gives it from this at the call memory (no wmono). Closed at the AU top by
      Sp/A_fkshwI.fkshw_I. *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  (** ed.2: the locals band's writable shadow at a call memory, from the invariant's heap (FKSHW through fkband_actxA) *)
  Lemma band_shw9 : forall F RNG (d : DS) s (m : mem) c, actx_siteA F ->
    MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
      (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
  Proof.
    intros F RNG d s m c AS MC.
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    assert (HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (AM.LBa F LA LBL) m).
    { unfold AM.LBa. unfold AM.MemInvAo in MO.
      repeat match goal with H : _ /\ _ |- _ => destruct H as [? ?] end. assumption. }
    exact (proj1 (A_fkbandA.fkband_actxA AI FKSHW F RNG _ LA LBL m AS HP)).
  Qed.

  (** STAGE P: the join +0xf1c (bits, value, both outputs zeroed), deflatePrime, the second deflatePending, then stage N; the
      model's hstore of the primed stream at n1 is the machine's re-filed slot *)
  Lemma au9P : forall F RNG0 RNG (d dM dJ : DS) (m0 m : mem) s c (slot : N) (z1 : zstrm) (ds1 ds2 : deflate_state)
      (hn1 b0 b1 b2 rc prc2 pend pbits K : Z) (hw pe pb : word)
      (x1 x10 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dJ s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dJ ->
    fr9 F m hw pe pb (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dJ -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N -> (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat ->
    dJ = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
           (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}) ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false -> ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds1 (b0 mod 18) (b1 + 256 * b2) = (ds2, rc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2 = (prc2, pend, pbits) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF (ZO_def z1 ds2) hn1)
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rc pend pbits))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc))) dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              x10 a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) x20 (wz b2) (wz b1) (wz (SHO (ac_fr F))) (wz (ac_fr F + 176))
              (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_JOIN) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM dJ m0 m s c slot z1 ds1 ds2 hn1 b0 b1 b2 rc prc2 pend pbits K hw pe pb
           x1 x10 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT SLL EJ B0R B1R B2R SCP SCS EPR EPD2.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9b F m PSL) as [_ SL192].
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    (* ==== the model's hstore first (a pure step) ==== *)
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    apply (A_hsiteA.implMDA_run_bind RNG _
             (fun dd => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dd
                               (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dd) e2))));
      [intros st0; reflexivity|].
    cbn [fst snd].
    set (dH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) e2)).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dJ s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rcT) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
    (* ==== +0xf1c: the join (au9_s7): bits, value, pend := 0, pbits := 0 ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s7 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (nthN slot (pws c) 0) b0 b1 b2 pe pb);
      [ exact AFr | exact AS | exact DJ | exact B0R | exact B1R | exact B2R | exact MI | exact PE | exact PB | exact SL192
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | ].
    intros m1 MU1 WM1 MI1 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(ac_fr F + 176, ac_fr F + 180); (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| left; split; lia]). }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dJ s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dJ s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dJ s m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & _).
    assert (FR91 : fr9 F m1 hw (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keepPP F m m1 hw pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1].
      intros x Hx R N1 N2. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. split; [lia| split; [lia| exact I]]. }
    (* ==== deflatePrime (deflatePrime_siteO_r2) ==== *)
    assert (NJ : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dJ) h_empty
                 = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |})
      by (rewrite EJ, d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePrime_siteO_r2 F RNG dJ s m1 c slot z1 ds1 hn1 (b0 mod 18) (b1 + 256 * b2));
        [ exact AOKs | exact FP | exact MC1 | exact DI | exact SLT | exact NJ
        | pose proof (Z.mod_pos_bound b0 18 ltac:(lia)); lia | lia | exact SCP | exact SCS
        | apply (stk9_shz0 F m1 _ AOK SZ1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.PRIME_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PRIME; vm_compute; reflexivity | exact FRM ]. }
    intros ms2 PO2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.dprime_postA_r2 in PO2.
    rewrite EPR in PO2. cbv beta iota zeta in PO2.
    destruct PO2 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc2 & m2 & -> & FRM2 & RCR & MC2 & DI2 & PR2).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PRIME) by (unfold W9.AU9_RET_PRIME; cbn; lia).
    (* the site's re-filed state is the model's hstore state (the slot written twice) *)
    assert (EDP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dJ
                    (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dJ) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})
                  = dH)
      by (unfold dH; rewrite EJ; apply sd_h_set_twiceA).
    rewrite EDP in MC2, DI2.
    pose proof (fr9_presVA AI F m1 m2 _ _ _ _ _ AOK S1 PR2 FR91) as FR92.
    pose proof FR92 as (_ & _ & _ & _ & _ & PE2 & PB2 & C222 & C242).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dH s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ2 & _).
    (* ==== +0xf60: s5 := rc ; the second deflatePending (au9_s8 ; deflatePending_siteO_r2) ==== *)
    eapply (W9.au9_s8 FR fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F)).
    assert (NP : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dH) h_empty = e2)
      by (unfold dH; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
    assert (SH22 : SHO (ac_fr F + 176) = SHO (ac_fr F) + 22) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    assert (SH24 : SHO (ac_fr F + 192) = SHO (ac_fr F) + 24) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePending_siteO_r2 F RNG dH s m2 c slot z1 ds2 hn1 (ac_fr F + 176) (ac_fr F + 192) (wz 0) (wz 0));
        [ exact AOKs | exact FP | exact MC2 | exact SLT | exact NP
        | lia | lia | lia | lia | clear - F32; Z.div_mod_to_equations; lia | clear - F32; Z.div_mod_to_equations; lia | lia
        | exact PE2 | exact PB2
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH22; exact C222]
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH24; exact C242]
        | exact (band_shw9 F RNG dH s m2 c AOKs MC2)
        | apply (stk9_shz0 F m2 _ AOK SZ2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PEND2; vm_compute; reflexivity | exact FRM2 ]. }
    intros ms3 PO3. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO3.
    rewrite EPD2 in PO3. cbv beta iota zeta in PO3.
    destruct PO3 as (v0 & v1 & v2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & v3 & v4 & v5 & v6 & fc3 & m3 & -> & FRM3 & PRCR & PDR & PBR
                     & MC3 & PE3 & PB3 & PR3 & MU3 & WM3).
    destruct (pend14_cellA ds2 prc2 pend pbits EPD2) as [EP EB]. rewrite EP in PE3. rewrite EB in PB3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PEND2) by (unfold W9.AU9_RET_PEND2; cbn; lia).
    pose proof (fr9_munchPP F m2 m3 hw (wz 0) (wz 0) (wz pend) (wz pbits) _ _ AOK S1 MU3 WM3 FR92 PE3 PB3) as FR93.
    assert (MFH : KS.mfA K d dH) by (rewrite <- EDP; apply mfA_sd_h9; exact MF).
    eapply (au9N F RNG0 RNG d dH m0 m3 s c (nthN slot (pws c) 0) pend pbits (b0 mod 18) (b1 + 256 * b2) rc K hw);
      try eassumption.
    - eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_trans; [exact PR1|].
      eapply FA.presFA_trans; [eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR2]|].
      eapply FA.presFA_widen; [| exact PR3]. intros a Ha. cbv beta in Ha. unfold winArmA, SF.A_TR_LOCALS. do 5 right. lia.
    - pose proof (Z.mod_pos_bound b0 18 ltac:(lia)). lia.
    - lia.
  Qed.

  Hypothesis deflateReset_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp AI glob_shzA.
  Hypothesis hset_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt librep hp AI glob_shzA.
  (** the representation facts the dsl_hset after a Z_OK reset needs, at the free librep / hp; the row discharges them at the
      AU instance: HN_CLEAR by Sp/LibRepDefA.minvc_hn_clearA, FIRST_DEF by librepA's slot_words_apartA / slot_repA (as
      AU_A13_proof.first_defA), LR_HP_SOME by LibRepA.hpA's definition *)
  Hypothesis HN_CLEAR : forall F RNG (d : DS) s (m : mem) c (slot : N) z ds n,
    MemInvAc librep hp AI glob_shzA F RNG d s m c -> (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    0 <= n < 2^64 -> (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR librep hp AI glob_shzA
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
         (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) (LRD.def_e_clearA z ds n)))
      F RNG d s m c.
  Hypothesis FIRST_DEF : forall (m : mem) (d : DS) ps LA LBL (slot : N),
    librep m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) = K_DEF ->
    nthN j ps 0 <> nthN slot ps 0.
  Hypothesis LR_HP_SOME : forall (o : zobj) (pv : Z), 0 < pv < 2^64 -> hp (Some o) pv.

  (** STAGE RS: deflateReset at +0xef0 (the slot re-filed at the old n), then rc != 0 -> stage X with s4 = 2 (DSL_SKIP), or
      dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED), +0xf18, and stage P *)
  Lemma au9RS : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (slot : N) (z : zstrm) (ds dsr ds2 : deflate_state) (zr : ZRet)
      (hn b0 b1 b2 rc prc2 pend pbits K : Z) (pe pb : word)
      (t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m (wz hn) pe pb (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    0 <= hn < 2^64 -> 0 < nthN slot (pws c) 0 < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2) = (ds2, rc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2 = (prc2, pend, pbits) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      ((if negb (zr_rc zr =? Z_OK)
        then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def (zr_strm zr) dsr) hn)
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP)
        else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def (zr_strm zr) ds2) (Z.land hn (Z.lnot DEF_USED)))
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rc pend pbits))
                  (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc))))
       dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR (wz W9.AU9_RET_RESET) (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) (wz (nthN slot (pws c) 0)) a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) (wz 2) (wz b2) (wz b1)
              (wz (SHO (ac_fr F))) (wz (ac_fr F + 176)) (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz AddrAU.f_deflateReset) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c slot z ds dsr ds2 zr hn b0 b1 b2 rc prc2 pend pbits K pe pb
           t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT NTH HNR PVP B0R B1R B2R ER EPR EPD2.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    assert (SLL : (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat)
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)); lia).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
    (* ==== deflateReset (deflateReset_siteO_r2): the slot re-filed at the old n ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflateReset_siteO_r2 F RNG dM s m c slot z ds hn);
        [ exact AOKs | exact FP | exact MC | exact DI | exact SLT | exact NTH
        | apply (stk9_shz0 F m _ AOK SZ); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_RESET; vm_compute; reflexivity | exact FRM ]. }
    intros ms8 PO8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.dreset_postA_r2 in PO8.
    rewrite ER in PO8. cbv beta iota zeta in PO8.
    destruct PO8 as (p0 & p1 & p2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & fc8 & m8 & -> & FRM8 & RRC & MC8 & DI8 & PR8).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_RESET) by (unfold W9.AU9_RET_RESET; cbn; lia).
    pose proof (fr9_presVA AI F m m8 _ _ _ _ _ AOK S1 PR8 FR9) as FR98.
    pose proof FR98 as (PSL8 & F98 & HN8 & ZH8 & WH8 & PE8 & PB8 & C228 & C248).
    assert (PRA8 : presFA AI F (winArmA F) m0 m8)
      by (eapply FA.presFA_trans; [exact PRA| eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR8]]).
    rewrite (wz_mod64_9 (zr_rc zr)).
    assert (RCR8 : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    (* ==== +0xef4: rc != 0 -> +0xfa0 | dsl_hset (au9_s6) ==== *)
    eapply (W9.au9_s6 FR fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m8 (nthN slot (pws c) 0) (zr_rc zr mod 2^64) hn);
      [ lia | lia | exact RCR8 | exact HNR | exact HN8
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | | ].
    - (* ===== rc != 0: the model files the reset stream at the old n ; DSL_SKIP ; stage X with s4 = 2 ===== *)
      intros RC1.
      assert (RCN : (zr_rc zr =? Z_OK) = false).
      { apply Z.eqb_neq. unfold Z_OK. intros E0. rewrite E0 in RC1. cbn in RC1. lia. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite RCN. cbn [negb].
      apply (A_hsiteA.implMDA_run_bind RNG _
               (fun dd => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dd
                                 (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dd)
                                    {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |}))));
        [intros st0; reflexivity|].
      cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      unfold QA9. cbn [fst snd].
      change DSL_SKIP with (Z.min 2 2).
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG
               (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                     (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM)
                        {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})) m0 s (Z.min 2 2) s0)).
      2: { intros ms'' H''. split; [exact FPK| exact H'']. }
      eapply (au9X F RNG d _ m0 m8 s c 2); try eassumption.
      + lia.
      + apply (arm_frame_mfA9s d _ K); [apply mfA_sd_h9; exact MF| lia].
    - (* ===== rc == 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (the n cleared first: HN_CLEAR), +0xf18, stage P ===== *)
      intros RC0.
      assert (RCZ : zr_rc zr = 0) by (clear - RC0 RRC; Z.div_mod_to_equations; lia).
      assert (RCB : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
      assert (STS : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
      { pose proof (DFU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. apply X. exact RCZ. }
      set (dR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                   (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM)
                      {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})) in *.
      assert (NTH8 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dR) h_empty
                     = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})
        by (unfold dR; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
      pose proof (HN_CLEAR F RNG dR s m8 c slot (zr_strm zr) dsr hn MC8 SLT NTH8 HNR STS) as MR8.
      destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dR s m8 c) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & LR8 & _).
      pose proof (land_not_used9 hn HNR) as N4R.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (hset_siteA_r2 F RNG dR s m8 c slot (LRD.def_e_clearA (zr_strm zr) dsr hn) (nthN slot (pws c) 0));
          [ exact AOKs | exact FP | exact MR8 | exact SLT | reflexivity
          | rewrite NTH8; reflexivity
          | intros j Hj Kj; apply (FIRST_DEF m8 dR (pws c) LA8 LBL8 slot LR8 SLT); [rewrite NTH8; discriminate| exact Hj| exact Kj]
          | unfold LRD.def_e_clearA; cbn [h_p]; apply LR_HP_SOME; exact PVP
          | lia
          | exact N4R
          | change (0 <= K_DEF < 2^31); unfold K_DEF; lia
          | unfold W9.AU9_RET_HSET; vm_compute; reflexivity | exact FRM8 ]. }
      cbv beta. intros ms9 PO9.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO9. cbv zeta in PO9.
      destruct PO9 as (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m9 & -> & MC9 & PWS9 & PR9).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_HSET) by (unfold W9.AU9_RET_HSET; cbn; lia).
      assert (EDJ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dR
                      (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dR) (LRD.def_e_clearA (zr_strm zr) dsr hn))
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                        (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) (LRD.def_e_clearA (zr_strm zr) dsr hn)))
        by (unfold dR; apply sd_h_set_twiceA).
      rewrite EDJ in MC9.
      pose proof (fr9_presVA AI F m8 m9 _ _ _ _ _ AOK S1 PR9 FR98) as FR99.
      pose proof FR99 as (PSL9 & _).
      destruct (slots9b F m9 PSL9) as [SL184 _].
      (* ==== +0xf18: s8 := &pending360.i (au9_s7h), the join ==== *)
      eapply (W9.au9_s7h FR fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F));
        [ lia | lia | exact SL184 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite RCB. cbn [negb].
      rewrite <- PWS9.
      eapply (au9P F RNG0 RNG d dM _ m0 m9 s _ slot (zr_strm zr) dsr ds2 (Z.land hn (Z.lnot DEF_USED)) b0 b1 b2 rc prc2 pend pbits K
                (wz hn) pe pb);
        try eassumption.
      + unfold LRD.def_e_clearA.
        apply KM2.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact N4R].
      + eapply FA.presFA_trans; [exact PRA8| eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR9]].
      + apply mfA_sd_h9. exact MF.
      + reflexivity.
      + intros _. exact (L9A.reset14_pending0 _ _ _ _ ER RCZ).
      + intros _. exact STS.
  Qed.

  (** the stream's status on the no-reset path (DEF_USED clear), at the free librep; the row discharges it by
      AU_A09_model.lr_def_unusedA at librepA *)
  Hypothesis DEF_UNUSED : forall (m : mem) (d : DS) ps LA LBL (slot : N) z ds n,
    librep m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    Z.land n DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE.

  (** STAGE MN: +0xea4 with want_def's NULL (s2 = 0): au9_s4's stores, +0xf9c, stage X with s4 = 2 (DSL_SKIP) *)
  Lemma au9MN : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (K : Z) (hw pe pb : word) (b22 b24 : byte) (b2w : word)
      (x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x24 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m hw pe pb b22 b24 ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) b2w a1 a2 a3 a4 a5 a6 a7 (wz 0) x19 x20 x21 x22
              (wz (SHO (ac_fr F))) x24 (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_U3) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c K hw pe pb b22 b24 b2w x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x24 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK MC DI FR9 PRA MF KR FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9 F m PSL) as [SL184 _].
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    (* ==== +0xea4: the four stores, s4 := 2, s2 = 0 -> +0xf9c (au9_s4) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s4 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m 0 b2w b22 b24 _ _);
      [ exact AFr | exact F8 | exact AS | exact DJ | lia | exact MI | exact SL184 | exact C22 | exact C24
      | apply L9.c4_cb4; exact PE | apply L9.c4_cb4; exact PB
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | | intros m' P1; exfalso; lia ].
    intros m1 _ MU1 WM1 MI1 C221 C241 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                  (ac_fr F + 176, ac_fr F + 180);
                                  (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25);
                                  (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N. rewrite ESB.
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]| apply Forall_nil]. }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dM s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dM s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m1 c)); exists LA, LBL, errv; exact MO1).
    assert (FR91 : fr9 F m1 hw (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keep4 F m m1 hw pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1| exact C221| exact C241].
      intros x Hx R N1 N2 N3 N4. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. rewrite ESB in N3, N4.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof FR91 as (PSL1 & F91 & HN1 & ZH1 & WH1 & PE1' & PB1' & C221' & C241').
    (* ==== +0xf9c (au9_xn), stage X ==== *)
    eapply (W9.au9_xn FR fc).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold QA9. cbn [fst snd].
    change DSL_SKIP with (Z.min 2 2).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG
             (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d dM m0 s (Z.min 2 2) s0)).
    2: { intros ms'' H''. split; [exact FPK| exact H'']. }
    eapply (au9X F RNG d dM m0 m1 s c 2); try eassumption.
    - lia.
    - exact (FA.presFA_trans AI F (winArmA F) m0 m m1 PRA PR1).
    - apply (arm_frame_mfA9s d dM K); [exact MF| lia].
  Qed.

  (** STAGE MS: +0xea4 with the stream (s2 = pv <> 0): au9_s4's stores, the first deflatePending (+0xed4), the reset test
      (au9_s5): stage RS, or the join and stage P (the slot as it is) *)
  Lemma au9MS : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (slot : N) (z : zstrm) (ds dsr ds2r ds2n : deflate_state) (zr : ZRet)
      (hn b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn K : Z) (nr : bool) (pe pb : word) (b22 b24 : byte)
      (x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x24 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m (wz hn) pe pb b22 b24 ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    0 <= hn < 2^64 -> 0 < nthN slot (pws c) 0 < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (prc0, pend0, pb0) ->
    (negb (Z.land hn DEF_USED =? 0) || negb (pend0 =? 0))%bool = nr ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2) = (ds2r, rcr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2r = (pcr, pendr, pbr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds (b0 mod 18) (b1 + 256 * b2) = (ds2n, rcn) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2n = (pcn, pendn, pbn) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      ((if nr
        then (if negb (zr_rc zr =? Z_OK)
              then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                     (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                        (ZO_def (zr_strm zr) dsr) hn)
                     (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP)
              else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                     (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                        (ZO_def (zr_strm zr) ds2r) (Z.land hn (Z.lnot DEF_USED)))
                     (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rcr pendr pbr))
                        (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcr))))
        else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def z ds2n) hn)
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rcn pendn pbn))
                  (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcn))))
       dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) (wz b2) a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) x20 x21 (wz b1)
              (wz (SHO (ac_fr F))) x24 (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_U3) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c slot z ds dsr ds2r ds2n zr hn b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn K nr
           pe pb b22 b24 x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x24 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT NTH HNR PVP B0R B1R B2R EPD0 ENR ER EPRr EPDr EPRn EPDn.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9 F m PSL) as [SL184 _].
    assert (SLL : (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat)
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)); lia).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    (* ==== +0xea4: the four stores, s4 := 2, s2 <> 0 -> deflatePending(s, &pend, &pbits) (au9_s4) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s4 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (nthN slot (pws c) 0) (wz b2) b22 b24 _ _);
      [ exact AFr | exact F8 | exact AS | exact DJ | lia | exact MI | exact SL184 | exact C22 | exact C24
      | apply L9.c4_cb4; exact PE | apply L9.c4_cb4; exact PB
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | intros m' P0; exfalso; lia | ].
    intros m1 _ MU1 WM1 MI1 C221 C241 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                  (ac_fr F + 176, ac_fr F + 180);
                                  (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25);
                                  (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N. rewrite ESB.
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]| apply Forall_nil]. }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dM s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dM s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & _).
    assert (FR91 : fr9 F m1 (wz hn) (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keep4 F m m1 (wz hn) pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1| exact C221| exact C241].
      intros x Hx R N1 N2 N3 N4. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. rewrite ESB in N3, N4.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    (* ==== the first deflatePending (deflatePending_siteO_r2) ==== *)
    assert (SH22 : SHO (ac_fr F + 176) = SHO (ac_fr F) + 22) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    assert (SH24 : SHO (ac_fr F + 192) = SHO (ac_fr F) + 24) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePending_siteO_r2 F RNG dM s m1 c slot z ds hn (ac_fr F + 176) (ac_fr F + 192) (wz 0) (wz 0));
        [ exact AOKs | exact FP | exact MC1 | exact SLT | exact NTH
        | lia | lia | lia | lia | clear - F32; Z.div_mod_to_equations; lia | clear - F32; Z.div_mod_to_equations; lia | lia
        | exact PE1 | exact PB1
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH22; exact C221]
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH24; exact C241]
        | exact (band_shw9 F RNG dM s m1 c AOKs MC1)
        | apply (stk9_shz0 F m1 _ AOK SZ1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PEND; vm_compute; reflexivity | exact FRM ]. }
    intros ms2 PO2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO2.
    rewrite EPD0 in PO2. cbv beta iota zeta in PO2.
    destruct PO2 as (v0 & v1 & v2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & v3 & v4 & v5 & v6 & fc2 & m2 & -> & FRM2 & PRC0 & PDR0 & PBR0
                     & MC2 & PE2 & PB2 & PR2 & MU2 & WM2).
    destruct (pend14_cellA ds prc0 pend0 pb0 EPD0) as [EP EB]. rewrite EP in PE2. rewrite EB in PB2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PEND) by (unfold W9.AU9_RET_PEND; cbn; lia).
    pose proof (fr9_munchPP F m1 m2 (wz hn) (wz 0) (wz 0) (wz pend0) (wz pb0) _ _ AOK S1 MU2 WM2 FR91 PE2 PB2) as FR92.
    assert (PRA2 : presFA AI F (winArmA F) m0 m2).
    { eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_trans; [exact PR1|].
      eapply FA.presFA_widen; [| exact PR2]. intros a Ha. cbv beta in Ha. unfold winArmA, SF.A_TR_LOCALS. do 5 right. lia. }
    pose proof FR92 as (PSL2 & _ & HN2 & _).
    (* ==== +0xed8: (hn & DEF_USED) != 0 || pend != 0 ? (au9_s5) ==== *)
    change DEF_USED with 256 in ENR.
    eapply (W9.au9_s5 FR fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m2 (nthN slot (pws c) 0) hn pend0);
      [ lia | lia | lia | lia | exact HNR | exact PDR0 | apply L9.c8_cb8; exact HN2 | exact PE2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia] | | ].
    - (* ===== DEF_USED or pending output: stage RS ===== *)
      intros NT. rewrite NT in ENR. subst nr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply (au9RS F RNG0 RNG d dM m0 m2 s c slot z ds dsr ds2r zr hn b0 b1 b2 rcr pcr pendr pbr K (wz pend0) (wz pb0));
        eassumption.
    - (* ===== neither: the join with the slot as it is, stage P ===== *)
      intros NF y10. rewrite NF in ENR. subst nr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
      apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
      destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & LR2 & _).
      eapply (au9P F RNG0 RNG d dM dM m0 m2 s c slot z ds ds2n hn b0 b1 b2 rcn pcn pendn pbn K (wz hn) (wz pend0) (wz pb0));
        try eassumption.
      + apply sd_h_same9; [exact SLL| exact NTH].
      + intros CHK. exact (L9A.pend_check14 ds prc0 pend0 pb0 EPD0 CHK PZ0).
      + intros _. exact (DEF_UNUSED m2 dM (pws c) LA2 LBL2 slot z ds hn LR2 SLT NTH UZ).
  Qed.

  (** the accounting after the op: QA9 is what implMDA of accountD 9 asks *)
  Lemma QA9_acct : forall F RNG0 (d : DS) (m0 : mem) (s0 : word) p s' RNG' ms',
    QA9 F RNG0 d m0 s0 p s' RNG' ms' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG'
      ((fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 9) r) (fst p) (snd p)) s'
      (fun r s'' RNG'' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG''
         /\ arm_postA librep hp AI glob_shzA F 9 d m0 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
              r s'' RNG'' ms'') ms'.
  Proof.
    intros F RNG0 d m0 s0 p s' RNG' ms' H. unfold QA9 in H. cbv beta.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (A_hsiteA.implMDA_run RNG' _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 9) (fst p) d0)));
      [intros st0; reflexivity|].
    exact H.
  Qed.

  (** the row's model op (   ) and the want_def site (ED.3) *)
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Hypothesis Z9 : zstepD 9%N = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_prime OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis want_def_siteA_r2 : WD.want_def_siteA_r2_stmt3 RESV librep hp AI glob_shzA.

  (** THE ARM: arm_stmtA 9 at the free librep / hp *)
  Theorem def_prime_A_r2_core : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 9%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1 TOP FP [c MC] PSL PSCR DI ROOM RSV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct ROOM as (ROOM0 & PRG). pose proof ROOM0 as (RPC & RTK & ROB).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & VFK & SMF3 & U2 & U1 & RV & VIM
                       & VAB & SMF0 & SMF2 & ATR).
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    destruct (L9.pscr9_split F m S32 F32 S0 S47 F0 F47 PSCR) as (F9 & (j8 & C504) & ZH & WH & (j1 & PE) & (j2 & PB) & C22 & C24).
    assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
    assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
    { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
    (* ==== the model: the op, then the accounting (QA9_acct) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [| exact (QA9_acct F RNG d m s0)].
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 9%N d)
      with (zstepD 9%N d).
    rewrite Z9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_prime.
    change (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.want_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa)
      with (WD.want_defA RESV).
    unfold arm_regsA. rewrite <- AU9_ENTRY_arm.
    (* ==== +0xe6c: s9 := op ; hn := 0 ; want_def(V, &hn) (au9_s0) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s0 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m j8);
      [ lia | lia | exact MI | exact C504 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    intros m1 MU1 WM1 MI1 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    assert (MO1 : AM.MemInvAo librep hp AI glob_shzA F RNG d s m1 c LA LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA;
        first [exact LR_FRAME | exact GS_FRAME | exact AOKs | exact MO | exact MU1 | exact WM1 | exact MI1 | lia]. }
    assert (PR01 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
        first [exact AOKs | exact HP | exact MU1 | exact WM1 | lia]. }
    assert (SHB5 : 0 <= SHO (ac_s1 F + 504) < 2^64) by (rewrite SH5; clear - ES S0 S47; lia).
    assert (SHO5 : outside [(ac_s1 F + 504, ac_s1 F + 504 + 8)] (SHO (ac_s1 F + 504)))
      by (cbn [outside]; split; [rewrite SH5; clear - ES SHI S0; lia| exact I]).
    assert (FR91 : fr9 F m1 (wz 0) (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248)).
    { eapply fr9_keepH;
        [ exact AOK | exact S1 | | exact (proj1 (keep_of_munch9 _ m m1 _ MU1 WM1 SHB5 SHO5))
        | exact (proj2 (keep_of_munch9 _ m m1 _ MU1 WM1 SHB5 SHO5)) | exact PSL | exact F9 | exact ZH | exact WH
        | apply cb4_c4A; exact PE | apply cb4_c4A; exact PB | exact C22 | exact C24 | exact C504' ].
      intros x Hx R N1 N2. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. split; [lia| exact I]. }
    pose proof FR91 as (_ & _ & _ & ZH1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS1 & SW1 & _).
    destruct (stk_room_sub9 m1 (ac_sp F) ARM_STACK_A WD.WD_STACK_A
                ltac:(unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia) SZS1 SW1)
      as (SZWD & SWWD).
    (* ==== want_def(V, &hn) (ED.3) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (want_def_siteA_r2 F RNG d s m1 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3 | exact PRG | exact ROOM0 | exact RSV
              | exact S1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (d2w_free_in9 _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact ZH1| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_WD) by (unfold W9.AU9_RET_WD; cbn; lia).
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw2 & HC2 & HW2). destruct (HNSH HN0) as (SH12 & SW12).
    (* the frame at m2 *)
    pose proof FR91 as (PSL1 & F91 & _ & ZH1' & WH1 & PE1 & PB1 & C221 & C241).
    assert (FR92 : fr9 F m2 hw2 (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248)).
    { eapply fr9_keepH;
        [ exact AOK | exact S1 | | exact SH12 | exact SW12 | exact PSL1 | exact F91 | exact ZH1' | exact WH1
        | exact PE1 | exact PB1 | exact C221 | exact C241 | exact HC2 ].
      intros x Hx R N1 N2. apply (PR2 x Hx). apply (fr9_client AI F _ x AOK S1); [| exact R| exact N1| exact N2].
      intros a [Ha|[_ Ha]]; [left; exact Ha| right; lia]. }
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply FA.presFA_widen; [| exact (FA.presFA_trans AI F _ m m1 m2 PR01 PR2)].
      intros x [X|[_ X]]; [left; exact X| right; right; right; right; left; unfold SF.A_SCR4; lia]. }
    assert (FP2 : fpA F RNG2) by exact (AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    assert (PCFE2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d2)
      by (pose proof (KS.mfa_pc _ _ _ MF2); pose proof (KS.mfa_fe _ _ _ MF2); lia).
    assert (PLP2 : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))
      by (rewrite (KS.mfa_prog _ _ _ MF2); exact PRG).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof (ax8A_entry9 librep hp AI glob_shzA F RNG2 d2 st2 m2 c2 LA2 LBL2 errv2 AOKs PCFE2 DI2 MO2) as AX2.
    (* ==== +0xe80: s2 := pv ; b <- dsl_choice 18 (au9_s1 ; A8_axA.ax8A_u8c) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s1 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_u8c librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F RNG2 m2 d2 d2 LA2 LBL2 (pws c2) (ac_sp F) [] 0 d2 st2 m2 c2 [] errv2 18%N);
      [ exact AX2 | exact AOKs | exact FP2 | exact PLP2 | lia | lia | lia | ].
    intros m3 y1 y11 y12 y13 y14 y15 AX3 KS3 UV3.
    pose proof KS3 as (_ & PR23).
    pose proof (fr9_presVA AI F m2 m3 _ _ _ _ _ AOK S1 PR23 FR92) as FR93.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U1) by (unfold W9.AU9_RET_U1; cbn; lia).
    (* ==== +0xe8c: s3 := the bits byte ; value <- dsl_u16: two dsl_u8 calls (au9_s2 ; AU_A02_proof.ax8A_u8M) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s2 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply AU2.ax8A_u8M; try eassumption.
    + rewrite AU2.u8DA_progA. exact PLP2.
    + lia.
    + lia.
    + intros m4 z1 z11 z12 z13 z14 z15 AX4 KS4 MU4 WM4 UV4.
      pose proof KS4 as (_ & PR34).
      pose proof (fr9_presVA AI F m3 m4 _ _ _ _ _ AOK S1 PR34 FR93) as FR94.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U2) by (unfold W9.AU9_RET_U2; cbn; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (W9.au9_s3 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply AU2.ax8A_u8M; try eassumption.
      * rewrite !AU2.u8DA_progA. exact PLP2.
      * lia.
      * lia.
      * intros m5 u1 u11 u12 u13 u14 u15 AX5 KS5 MU5 WM5 UV5.
        pose proof KS5 as (_ & PR45).
        pose proof (fr9_presVA AI F m4 m5 _ _ _ _ _ AOK S1 PR45 FR94) as FR95.
        rewrite UV4, UV5.
        apply A_hsiteA.implMDA_retD'.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U3) by (unfold W9.AU9_RET_U3; cbn; lia).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta zeta.
        (* ==== the invariant, the frame and the meter at m5 ==== *)
        pose proof AX5 as (MO5 & _ & _ & _ & PR25 & EH5 & _ & _ & _ & MF25 & DI5 & EPS5 & _).
        assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG2 _ st2 m5 _)
          by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG2 _ st2 m5 _)); eexists _, _, _; exact MO5).
        assert (PRA5 : presFA AI F (winArmA F) m m5) by exact (FA.presFA_trans AI F _ m m2 m5 PRA2 PR25).
        assert (MF5 : KS.mfA (6 + 0) d _) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [exact MF2| exact MF25| lia| lia]).
        set (b0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))) in *.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))) as B0R.
        fold b0 in B0R.
        rewrite UV3, <- (M9.bits18_9A b0 B0R).
        destruct w as [[[[slot hnv] z] ds]|].
        -- (* ===== the stream at pv: stage MS ===== *)
           destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW2. subst hw2.
           assert (NTH5 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                             (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d2)))))))
                             h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
             by (rewrite EH5; exact NTH2).
           assert (PV5 : nthN slot (pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))))
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2)))))))
                               0 = pv)
             by (rewrite EPS5; exact PWS2).
           rewrite <- PV5. rewrite <- PV5 in PVP.
           cbn [fst snd].
           match type of UV4 with _ = ?v => set (b1 := v) in * end.
           match type of UV5 with _ = ?v => set (b2 := v) in * end.
           assert (B1R : 0 <= b1 < 256) by (unfold b1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range).
           assert (B2R : 0 <= b2 < 256) by (unfold b2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range).
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds) as [[prc0 pend0] pb0] eqn:EPD0.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
           cbv beta iota zeta.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds (b0 mod 18) (b1 + 256 * b2)) as [ds2n rcn] eqn:EPRn.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2n) as [[pcn pendn] pbn] eqn:EPDn.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2)) as [ds2r rcr] eqn:EPRr.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2r) as [[pcr pendr] pbr] eqn:EPDr.
           destruct ((negb (Z.land hnv DEF_USED =? 0) || negb (pend0 =? 0))%bool) eqn:ENR; cbv beta iota.
           ++ rewrite EPRr. cbv beta iota. rewrite EPDr. cbv beta iota.
              eapply (au9MS F RNG RNG2 d _ m m5 st2 _ slot z ds dsr ds2r ds2n zr hnv b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn
                        (6 + 0) true (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248));
                try eassumption.
              lia.
           ++ change (negb (Z_OK =? Z_OK)) with false. cbv beta iota.
              rewrite EPRn. cbv beta iota. rewrite EPDn. cbv beta iota.
              eapply (au9MS F RNG RNG2 d _ m m5 st2 _ slot z ds dsr ds2r ds2n zr hnv b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn
                        (6 + 0) false (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248));
                try eassumption.
              lia.
        -- (* ===== want_def gave NULL: stage MN ===== *)
           subst pv.
           eapply (au9MN F RNG RNG2 d _ m m5 st2 _ (6 + 0) hw2); try eassumption.
           lia.
  Qed.
End Stages9.
