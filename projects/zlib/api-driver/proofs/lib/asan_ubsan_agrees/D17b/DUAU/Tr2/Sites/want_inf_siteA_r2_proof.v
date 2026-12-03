(*                      (                                     ;            's YES       ,     step 1): the PROOF of the AU
   site                                      (my statement, ADDITIVE ed.3         ): want_inf_siteA_r2_proof3 proves
   want_inf_siteA_r2_stmt3 (the post with hn's shadow byte kept) and want_inf_siteA_r2_proof the unchanged ed.2
   want_inf_siteA_r2_stmt (by the statement file's stmt3 -> stmt), at LIB = LibRepA.librepA srep_defA srep_infA trepA tfpA
   with the representations, hp, AI and glob_shzA free (the 11-15 instance form). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2_proof.
   ROUTE: the 11-15 Both DUA/Sp/A_wisiteA.v's proof (the text below; its history comments are kept), ported by
                    (TOOLS         ) from the UNREPLAYED       copy, then adapted to the r2 frame form of my statement:
   - the call's sp is ac_sp F (= s1; FSZ : sp = ac_sp F); the 11-15 caller frame cells flo ++ C8 hv0 :: fhi are gone, so
     every callee gets want_inf's own frame WF8, which ends at ac_sp F;
   - hn = 0 \/ the scratch word s1 + A_SCR4 ABOVE sp: its two stores through hn (after dsl_hget's hit, after dsl_hput) are
     closed by          's Sp/A_hnslotA (minvc_hnA, presFA_hnA, hn_cell_keepA, hn_sh_ofA / hn_sh_keepA) and the two
     local lemmas hn_shbyte_presW / hn_shbyte_storeW (the r3 shadow-byte conjunct);
   - new_stream: the placed site statement                           (         ) as a Section hypothesis, in place of
     the 11-15 kit lemma A_newstreamSA.new_stream_siteA (                    callee sites as hypotheses);
   - A_nsiteS -> the placed                     (renames only); ACI_SSP / ACI_BUFH / ACI_RSEG in the canonical AU text;
     GS_FRAME and eight ACI facts are FIELDS of ONE hypothesis LAWSA : Sites/AsanLawsA_r2.asan_lawsA_r2 (                  );
   -      speed: named arithmetic facts for the walk lemmas' premises, `clear -` before the big-context lias, two pure
     lemmas lifted out of the theorem, and the Qed split three ways: wi_hitW / wi_missW by dsl_hget's answer (over
     wi_bodyW, taken from the statement by Ltac) and wi_createT, the create path's tail from inflateInit2_'s return
     (generated from a Show       by                 the proof state there as its statement, the original tactics).
   Symbol plus offset only; the ASan layout constants 0x7fff7f800000 / 0x7fff7000 / 0x10007fff8000 keep the 11-15 hex
   spelling (            rows). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* reloc14 1d6f07f3ac9c1dc24f38a374eb5d8eb3 *)
(* pc-inflate (          /        step (3): the want_inf site, WI_TAIL; r0           ): the proof of
   A_wisiteS.want_inf_siteA_stmt (r1) at the library representation LibRepA.librepA, the instance the arms run at.
   want_inf's walk is A_wantinfWA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - inflateInit2_: A_i2wStmt.inflateInit2_stmtA (Section hypothesis, pc-inflate's form (i) whole call);
   - dsl_note: A_nsiteS.note_siteA_stmt (Section hypothesis,       's), at librepA on a failed create and at
     A_hputLS.librepPendA on a good one;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (Section hypothesis, pc-inflate's), the pending
     representation introduced by A_hputLS.PEND_INTRO_A. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Strings.String.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wantinfWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputLS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zleafA.   (* LibRepA revision 8 (zlib 1.4): the call's leaf *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.   (* LibRepA revision 8: the CARq / CARw steps *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetAW.   (* walk-split re-point: the lemma lives in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW.   (* walk-split re-point: the lemma lives in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require new_stream_siteA_r2 AsanLawsA_r2.   (* r2: new_stream's AU site statement (         , placed l0bk), a Section hypothesis *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hnslotA ASpPres ASpKit.   (* r2: the hn slot above ac_sp F (         's kit); presFA_weaken / presFA_trans *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** a shadow fact of application memory rides through a write to the stack (above the shadow band) *)
Lemma u8ro_shadow_keepW : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P < 2 ^ 47 -> Z.of_nat (length bs) <= 2 ^ 45 ->
  0x7fff7f800000 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  left. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** ... and through a write outside the shadow band (below it, or above its end) *)
Lemma u8ro_shadow_keepW2 : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P ->
  shadow_of P + Z.of_nat (length bs) <= SHB + 2 ^ 44 ->
  hi <= SHB \/ SHB + 2 ^ 44 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  assert (SL : SHB <= shadow_of P)
    by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  lia.
Qed.

(** the shadow of an application range ends inside the shadow band *)
Lemma shadow_end_bandW : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= SHB + 2 ^ 44.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** one dsl_u8 read moves only the program counter: mfA 1 *)
Lemma mfA_u8A : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a range ending on a granule boundary that the runtime accepts has a zero shadow *)
Lemma shz_al_shz0W : forall m P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len -> shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

Lemma land15W : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x H. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

(** every window-bits value want_inf passes is one inflateReset2 accepts *)
Lemma iwb_okW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_ok
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of (8 + bs) md).
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_ok, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_bits.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb].
  all: repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end.
  all: rewrite ?land15W by lia.
  all: split; [lia|].
  all: first [ (left; Z.div_mod_to_equations; lia) | (right; Z.div_mod_to_equations; lia) ].
Qed.

(** ... and lies in int range (inflateInit2_stmtA's premise) *)
Lemma iwb_rangeW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  -15 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of (8 + bs) md <= 47.
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb]; lia.
Qed.

(** a choice is below its bound *)
Lemma choiceDA_ltW : forall n (d : DS), (0 < n)%N -> (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n d) < n)%N.
Proof.
  intros n d Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA d) as [b d1]. cbn [fst].
  destruct (N.eqb_spec n 0) as [E|E]; [lia| apply N.mod_lt; lia].
Qed.

Lemma choiceDA_sndW : forall n (d : DS), snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n d) = snd (u8DA d).
Proof. intros n d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA d). reflexivity. Qed.

(** the D-state bookkeeping of the create path: a read, the grant, the call's tick, the note *)
Lemma mfA_u8A0 : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma mfA_transW : forall k1 k2 (d d' d'' : DS), mfA k1 d d' -> mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' MA MB H1 H2.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

(** two steps of one grade, the first ticking and the second printing *)
Lemma mfA_joinW : forall k (d d' d'' : DS), mfA k d d' -> mfA k d' d'' -> d_alloc_n d'' = d_alloc_n d' ->
  d_out_bytes d' = d_out_bytes d -> mfA k d d''.
Proof.
  intros k d d' d'' MA MB EA EO.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma mfA_zgrantW : forall (d : DS) p t, d_pc d <= d_fe d -> mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma mfA_allocW : forall (d : DS) bl k, d_pc d <= d_fe d -> d_alloc_n d <= k <= d_alloc_n d + 1 ->
  mfA 1 d (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k H Hk. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma mfA_of_mfW : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Lemma vm_wf_allocW : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

Lemma dinv_allocW : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
Proof.
  intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply vm_wf_allocW; assumption.
Qed.

Lemma NoDup_app_disjW : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
  inversion N1 as [|? ? NI N1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the grants' ids join the table's: fresh, distinct, below the new tick count *)
Lemma ids_ok_growW : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
  (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
Proof.
  intros nb bl n k [FB DB] NBI NBD Hk. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
  - rewrite map_app. apply NoDup_app_disjW; [exact NBD| exact DB|].
    intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
    rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
Qed.

(** the bytes of want_inf's note *)
Lemma mod64_mod32W : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl_hput's D-state step: its slot read, the victim's destructor (blocks only) and the new table *)
Lemma mfA_hputW : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mfA 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC. pose proof (mfA_u8A0 dA PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mfA_transW; [exact M| | lia| lia].
  destruct M. rewrite E. unfold hclr. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** the length of a decimal rendering (DU/Sp/U_fr_note's three lemmas, copied so the closure stays small) *)
Lemma udigits_aux_lengthW : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthW : forall v, (1 <= length (DslBytes.udecZ v) <= 24)%nat.
Proof.
  intros v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (DslBytes.udigits_aux v 24) with (if v =? 0 then [] else DslBytes.udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthW 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthW : forall v, (1 <= length (DslBytes.sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold DslBytes.sdecZ. pose proof (udecZ_lengthW (- v)). pose proof (udecZ_lengthW v).
  destruct (v <? 0); cbn [length]; lia.
Qed.

(** want_inf's note line, its length and its bytes (DU/Sp/A_wantinfT.wi_line) *)
Definition wi_lineW (wb rc : Z) : list Z :=
  DslBytes.s "want_inf wb=" ++ DslBytes.sdecZ wb ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ nl.
Lemma wi_line_lenW : forall wb rc, 1 <= zlength (wi_lineW wb rc) <= 239.
Proof.
  intros a b. unfold wi_lineW, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthW a) as L1. pose proof (sdecZ_lengthW b) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (DslBytes.sdecZ a). generalize dependent (DslBytes.sdecZ b). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wi_line_bytesW : forall wb rc, Forall (fun ch => 0 <= ch < 256) (wi_lineW wb rc).
Proof.
  intros a b. unfold wi_lineW, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma vnote_alloc_nW : forall l (d : DS),
  d_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d) = d_alloc_n d.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA.
  destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity.
Qed.

(** a store window above [B] misses every range below it *)
Lemma disjoint_from_aboveW : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(** r2 speed (    ): a 4096-byte run's size by computation, not cbn *)
Lemma cb_size4096W : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.

(**          's cells ride through stores above the image *)
Lemma aef_cells_munchW : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)].
  rewrite cb_size4096W. lia.
Qed.

(** the number of shadow bytes of a range in application memory is small *)
Lemma nshz_smallW : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> Z.of_nat (nshz P len) <= 2 ^ 45.
Proof.
  intros P len H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** r2 speed (    ): u8ro_shadow_keepW2 for a step with TWO windows (11-15: a local assert KW3 in the theorem, whose
    lias ran in the theorem's whole context) *)
Lemma u8ro_shadow_keepW3 : forall (mA mB : mem) lo1 hi1 lo2 hi2 P0 (bs0 : list byte),
  u8ro psegs mA (shadow_of P0) bs0 -> munch [(lo1, hi1); (lo2, hi2)] mA mB -> 0 <= P0 ->
  shadow_of P0 + Z.of_nat (length bs0) <= SHB + 2 ^ 44 ->
  hi1 <= SHB \/ SHB + 2 ^ 44 <= lo1 -> hi2 <= SHB \/ SHB + 2 ^ 44 <= lo2 ->
  u8ro psegs mB (shadow_of P0) bs0.
Proof.
  intros mA mB lo1 hi1 lo2 hi2 P0 bs0 HK MUK HPK HLK HK1 HK2. eapply u8ro_transport; [exact HK| exact MUK|].
  cbn [disjoint_from].
  assert (SLK : SHB <= shadow_of P0)
    by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  split; [lia| split; [lia| exact I]].
Qed.

(** the note site OPENED (      's A_nsiteSo.note_siteAo_stmt         ,           FIT       ): MemInvAo in and out at the
    caller's LA / LBL / errv, so dsl_hput after the note keeps the entry arena writable *)

Section WisiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the runtime contract dsl_zalloc's zeroing runs *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst): the library before the new stream's grant is kept
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** inflateInit2_stmtA states the new stream at the concrete representation (ZiRepA.srep_infA), the instance the arms
      run at; at that instance this is the identity *)
  Hypothesis SRINF : forall m L HA pv z st,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st -> srep_infA m L HA pv z st.
  (** the image ranges and globals' shadow (A_ksiteA's): r2,                     ONE hypothesis, the AU laws record
      (sites/au/AsanLawsA_r2 ed.2; discharged once by AsanLawsInstA_r2), its fields projected under the 11-15 names and
      in the 11-15 text; only the two RELRO laws, which are not fields, stay separate *)
  Hypothesis LAWSA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWSA.
  Let ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWSA.
  Let ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWSA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWSA.
  Let ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWSA.
  Let ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWSA.
  Let ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWSA.
  Let ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWSA.
  Let ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv
    := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWSA.
  (** the calls' contracts *)
  Hypothesis I2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.inflateInit2_stmtA AI RESV.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  (** the note at the pending library, OPENED (A_nsiteSo: dsl_hput then keeps the entry arena) *)
  Hypothesis NOTE_P : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise) *)
  (** r2: new_stream's site (sites/au/new_stream_siteA_r2 c842b607,          ; 11-15 A_newstreamSA.new_stream_siteA) *)
  Hypothesis new_stream_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.new_stream_siteA_r2.new_stream_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" inflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept (as A_ksiteA.minvo_frameK), for a step that
      also moved V's cells and the D-state's read fields *)
  Lemma minvo_closeW : forall F RNG (d d' : DS) s m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo LIB hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof (ll_frameA _ _ LAWS) as LR_FRAME. pose proof (ll_vmA _ _ LAWS) as LR_VM.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.librep_frame_armA; try eassumption.
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
               by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.errno_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.vhull_okA_mono;
            [exact VH| exact WM| fprf]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** a block of the callers' list is apart from a block placed after it in the heap's list (NoDup) *)
  Lemma blk_apart_newW : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b lb ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the opened invariant at another representation of the library, the rest kept *)
  Lemma minvo_swapW : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> L2 m d (pws c) LA LBL ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros L1 L2 F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) L2'.
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj L2' REST))))))).
  Qed.

  (** ... and from every block of the list around it *)
  Lemma blk_apart_in2W : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b (lb ++ rest) ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app. left. rewrite <- E. apply in_map. exact Hb.
      - apply in_or_app. right. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk)).
    { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
        [left; exact Hb| right; right; exact Hb]. }
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the library at one header map through a store that misses its blocks, dsl.c's statics and their shadow *)
  Lemma libx_munchW : forall W m m' (d : DS) ps LA LBL HA,
    librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA -> munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) -> outside W a) ->
    librepAx srep_defA srep_infA trepA tfpA m' d ps LA LBL HA.
  Proof.
    intros W m m' d ps LA LBL HA LX MU WM OUT.
    destruct REPL as (SDF & SIF & _ & _ & TRF & TFP & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_frame_genA
      with (Sx := fun a => A_DSLC_LO <= a < A_DSLC_HI) (m := m).
    all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.statics_rngA_dslc
               | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc | exact LX | idtac ].
    intros a Ha HP. split; [apply MU; rewrite wa_unsigned by lia; exact (OUT a Ha HP)| apply WM].
  Qed.

  (** r3: hn's shadow byte rides through presFA (winVA F) (A_hnslotA.hn_sh_keepA's argument, at the byte) *)
  Lemma hn_shbyte_presW : forall F (m m' : mem) hn, actx_siteA F -> presFA AI F (winVA F) m m' ->
    ac_sp F <= hn -> hn + 8 <= 2 ^ 47 ->
    m' (Mem.wa (shadow_of hn)) = m (Mem.wa (shadow_of hn)) /\
    (wview psegs m (Mem.wa (shadow_of hn)) <> None -> wview psegs m' (Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros F m m' hn AOK PR H1 H2.
    assert (VB : V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band hn ltac:(lia)) as (SB1 & SB2).
    unfold HIGHMEM_LO in SB2.
    apply PR; [unfold SHB in *; lia|].
    right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.

  (** r3: ... and through the store to hn's word (the shadow band lies below HighMem, the stack above it) *)
  Lemma hn_shbyte_storeW : forall (m m' : mem) hn, munch [(hn, hn + 8)] m m' -> wmono psegs m m' ->
    HIGHMEM_LO <= hn -> hn + 8 <= 2 ^ 47 ->
    m' (Mem.wa (shadow_of hn)) = m (Mem.wa (shadow_of hn)) /\
    (wview psegs m (Mem.wa (shadow_of hn)) <> None -> wview psegs m' (Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros m m' hn MU WM H0 H1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band hn ltac:(unfold HIGHMEM_LO in H0; lia)) as (SB1 & SB2).
    unfold SHB in SB1.
    split; [| apply WM].
    apply MU. cbn [outside]. rewrite Mem.wa_unsigned by (unfold HIGHMEM_LO in *; lia). split; [lia| exact I].
  Qed.

  (** r2 speed (      one Qed of 2.58 s u): the statement after its first three binders (F RNG d), taken FROM the
      statement by Ltac, so that the proof splits by dsl_hget's answer into two lemmas, one Qed each *)
  Definition wi_bodyW :=
    ltac:(let t := eval unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 in
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIB hp AI glob_shzA) in
          lazymatch t with
          | forall (F : ?TF) (RNG : ?TR) (d : ?TD), @?B F RNG d => exact B
          end).

  Lemma wi_splitW :
    (forall F RNG d, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) <> None -> wi_bodyW F RNG d) ->
    (forall F RNG d, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) = None -> wi_bodyW F RNG d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Proof.
    intros H1 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3. intros F RNG d.
    destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d)) as [g|] eqn:E.
    - exact (H1 F RNG d ltac:(rewrite E; discriminate)).
    - exact (H2 F RNG d E).
  Qed.

  (** the case dsl_hget finds a live K_INF stream (hit0 / hitN) *)
  Lemma wi_hitW : forall F RNG d, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) <> None -> wi_bodyW F RNG d.
  Proof.
    intros F RNG d HC0. unfold wi_bodyW.
    intros s m c LA LBL errv hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR PLP ROOM RSV S1SP SZW SWW HNS0 RA2 FRM0.
    (* r2: the call sp is ac_sp F (= s1, arm_stmtA's premise); it is named sp, as in the 11-15 text, with FSZ : sp = ac_sp F
       (11-15: sp + |caller frame| = ac_sp F; the caller frame cells flo ++ C8 hv0 :: fhi are gone on r2) *)
    remember (ac_sp F) as sp eqn:FSZ in |- *.
    (* the hn premise under a unit binder (         's speed note: a bare disjunction slows unrelated lias), opened only
       at the hn branches *)
    pose proof (fun _ : unit => HNS0) as HNSu. clear HNS0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the 11-15 premises' r2 forms: sp mod 16, the room below sp for want_inf's chain *)
    assert (SP16 : sp mod 16 = 0) by (rewrite FSZ; clear - A32; Z.div_mod_to_equations; lia).
    assert (SPLO : ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A <= sp)
      by (rewrite FSZ; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    (* the stack below the call's sp, and its footprint *)
    assert (STL : stk psegs m (ac_lo F) sp) by (rewrite FSZ; exact STK).
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* r2 speed (    ): the walk lemmas' Section premises (A_wantinfWA HvA / Hhn / LO / LOA / SPH), once *)
    assert (ZH : zu64 hn).
    { unfold zu64. destruct (HNSu tt) as [->|(HNE & _ & _ & HNT & HNB)]; [lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in HNE. clear - HNE S1SP HNB AB47 ALS ALO AL. lia. }
    assert (LO64 : ac_lo F + 64 <= sp) by (clear - FSZ SPLO ALS; lia).
    assert (LOAT : ATOP <= ac_lo F) by (clear - ALO; lia).
    assert (SPH64 : sp <= 2^64) by (clear - FSZ AAB AB47; lia).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_infA, ZArmsGen.want_inf.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget Lz K_INF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_INF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* ==== want_inf's prologue (A_wantinfWA.wi_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 FR1 SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_inf's frame *)
    assert (DJF : forall A n, A + n <= sp - 64 \/ sp <= A -> disjoint_from [(sp - 64, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 0x7fff7f800000 <= sp - 64) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply nshz_smallW; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply u8ro_shadow_keepW; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_smallW (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -64) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply nshz_smallW; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -64) [C8 (wz 0)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in FR1.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. exact (proj1 FR1). }
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -64)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, K_INF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetAW.dsl_hget_specA RNG (sp + -64) (V_A F) (sp + -64) (wz 0) c
                (to_bytes (d_prog d)) K_INF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      all: first [ (unfold K_INF; lia) | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia) | lia
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET; cbn; lia).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply mfA_u8A; exact PCFE).
    (* memory so far: want_inf's frame and the slot below it, V's pc word *)
    assert (MU02 : munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { intros m' MU'. unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU'|].
      rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 128, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_inf's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -64) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 nw).
    { intros nw NW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in *.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      change [C8 nw; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 nw] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app. split; [exact NW|].
      eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
      cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_INF stream in [slot] ======== *)
      destruct HG as (Ee & SLT & HK & pv & HRES & HPP & PVR & PW).
      rewrite HRES in NC2. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_n] in NC2 |- *. rewrite HRES. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p].
      (* the slot holds a K_INF stream (the library's kinds law) *)
      pose proof (vw_h_len _ WF) as HL16.
      assert (INE : In e (d_h d)).
      { rewrite Ee. rewrite nthN_nth. apply nth_In. lia. }
      destruct (ll_kindsA _ _ LAWS m d (pws c) LA LBL e LR INE) as (_ & (KI & _) & _).
      destruct (KI HK) as (z & st & EP).
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & HNR). cbn beta in HNR.
      assert (PV0 : 0 < pv) by (rewrite EP in HPP; exact (ll_hp_nzA _ _ LAWS _ _ HPP)).
      destruct (HNSu tt) as [HN0|HNS].
      + (* hn = NULL: return pv (A_wantinfWA.wi_hit0A) *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_hit0A RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2 | idtac ]
             end.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
        (* the stack at m2, up to the call's sp = ac_sp F (r2: no caller frame cells) *)
        assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)) by (rewrite <- FSZ; exact STF).
        assert (WA : warmA F [(sp - 128, sp); (V_A F + 16, V_A F + 24)] []).
        { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
          right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
        assert (SI : scr_ivsA LA []) by (intros iv []).
        destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)), pv.
        split; [subst sp; reflexivity|]. split; [exact FRM0|].
        split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
            [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
            | exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| | reflexivity| | | exact V2
            | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl| exact KPg| exact KCf
            | exact KSc| exact KAn].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
          - exact (SZ0K m2 MU02).
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
        (* r2: the post's window is V \/ the hn word; with hn = NULL that is V's *)
        split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI);
                [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
                   first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA
                         | exact SI ]
                | intros a Ha; left; exact Ha]|].
        split; [exact DI1|]. split; [exact MF1|].
        split; [intros a _ _ W; apply WM02; exact W|].
        (* r2: the hn cell clause holds vacuously (hn = NULL) *)
        split; [intros HNZ; exfalso; exact (HNZ HN0)|].
        split; [intros HNZ; exfalso; exact (HNZ HN0)|].
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k0 p0 n0] eqn:EN.
          cbn in HK, EP |- *. subst k0 p0. reflexivity. }
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
      + (* r2: hn = the scratch word s1 + A_SCR4, ABOVE the call's sp (no caller frame cells): *hn = n, return pv
           (A_wantinfWA.wi_hitNA); the store is closed by A_hnslotA (         ) *)
        destruct HNS as (HNE & (hv & HV0) & SZH0 & HNT & HNB).
        assert (HNS1 : sp <= hn)
          by (rewrite FSZ, HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia).
        assert (HNZ : hn <> 0) by (clear - HNS1 FSZ ALS ALO AL; lia).
        assert (HN8 : hn mod 8 = 0)
          by (rewrite HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4;
              clear - A32; Z.div_mod_to_equations; lia).
        (* the cell and its shadow at m2: m -> m2 wrote only below sp and V's pc word *)
        assert (HV2 : rw_cells psegs m2 hn [C8 hv]).
        { eapply rw_cells_transport; [exact HV0| exact MU02| exact WM02|]. cbn [disjoint_from cells_size csize Nat.add].
          unfold VSIZE in *. repeat split; lia. }
        assert (SZH2 : shz0 psegs m2 hn 8).
        { unfold shz0 in *. eapply u8ro_transport; [exact SZH0| exact MU02|].
          rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
          destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
        assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
        assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of hn) 1).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
            unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        (* the stack at m2 up to ac_sp F: dsl_hget's stack below want_inf's frame, then the frame *)
        assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
        { pose proof (FR2 _ NC2) as FRW2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in FRW2.
          pose proof (stk_release psegs m2 (ac_lo F) (sp + -64) _ ST2 FRW2 ltac:(lia)) as X.
          cbn [cells_size csize Nat.add] in X. replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
          rewrite <- FSZ. exact X. }
        assert (WA : warmA F [(sp - 128, sp); (V_A F + 16, V_A F + 24)] []).
        { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
          right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
        assert (SI : scr_ivsA LA []) by (intros iv []).
        destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
        (* the invariant closed at m2, before the store (the 11-15 way, warmA over want_inf's frame and V's pc word) *)
        assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c))).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
            [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
            | exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| | reflexivity| | | exact V2
            | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl| exact KPg| exact KCf
            | exact KSc| exact KAn].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
          - exact (SZ0K m2 MU02).
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
        assert (PR02 : presFA AI F (winVA F) m m2).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
            first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_hitNA RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2
                             | exact HV2 | idtac ]
             end.
        intros m3 MU3 WM3 MI3 HC3.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
        assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM02| exact WM3]).
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), pv.
        split; [subst sp; reflexivity|]. split; [exact FRM0|].
        (* the invariant across the store above ac_sp F (A_hnslotA.minvc_hnA) *)
        split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvc_hnA LIB hp AI glob_shzA
                    (ll_frameA _ _ LAWS) GS_FRAME);
            [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| clear - HNS1 FSZ; lia| exact HNB]. }
        (* the window: V before the store, V \/ the hn word across it (A_hnslotA.presFA_hnA) *)
        split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans AI).
          - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI); [exact PR02|].
            intros a Ha; left; exact Ha.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
              [exact AOK| exact HP| exact MU3| exact WM3| clear - HNS1 FSZ; lia| clear - HNB AB47; lia]. }
        split; [exact DI1|]. split; [exact MF1|].
        split; [intros a _ _ W; apply WM03; exact W|].
        (* the hn cell holds the stream's n *)
        split; [intros _; exists (wz (h_n e)); split; [exact HC3| reflexivity]|].
        (* r3: hn's shadow byte, through the stretch (PR02) and the store (MU3) *)
        split.
        { intros _.
          destruct (hn_shbyte_presW F m m2 hn AOK PR02 ltac:(clear - HNS1 FSZ; lia) ltac:(clear - HNB AB47; lia)) as [ES1 WS1].
          destruct (hn_shbyte_storeW m2 m3 hn MU3 WM3 ltac:(clear - HNS1 FSZ ALS ALO AL; unfold HIGHMEM_LO; lia)
                      ltac:(clear - HNB AB47; lia)) as [ES2 WS2].
          split; [congruence| intros X; apply WS2, WS1, X]. }
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k1 p1 n1] eqn:EN.
          cbn in HK, EP |- *. subst k1 p1. reflexivity. }
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
    - (* ======== miss: create one ======== *)
      exfalso. apply HC0. reflexivity.
  Qed.

  (** r2 speed (      wi_missW's Qed): the create path's tail from inflateInit2_'s return, cut at that call's
      continuation; the statement is the proof state there (a Show      ,               ), the proof the original
      tactics *)
  Lemma wi_createT :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_INF d = (None, d1)),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn : Z),
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (DI : dinv d),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (HTR : In [ABase.AMALLOC_PC; AddrAU.f_fa_zalloc_hook + 92] (ABase.al_U (ac_L F))),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (SZW : stk_shz0 psegs m (ac_sp F) (64 + 64 + 32768)),
    forall (SWW : stk_shw psegs m (ac_sp F) (64 + 64 + 32768)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (sp : Z),
    forall (FSZ : sp = ac_sp F),
    forall (HNSu : () → hn = 0 ∨ hn = ac_s1 F + ASpFrame.A_SCR4 ∧ (∃ w0 : word, rw_cells psegs m hn [C8 w0]) ∧ shz0 psegs m hn 8 ∧ hn + 8 <= ABase.al_top (ac_L F) ∧ hn + 8 <= ac_ab F),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG 65536 (AddrAU.img_hi - 65536)),
    forall (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of AddrAU.img_hi - shadow_of 65536)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - ARM_STACK_A + (64 + 64 + 32768) <= sp),
    forall (STL : stk psegs m (ac_lo F) sp),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (ZH : zu64 hn),
    forall (LO64 : ac_lo F + 64 <= sp),
    forall (LOAT : ATOP <= ac_lo F),
    forall (SPH64 : sp <= 2 ^ 64),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
    forall (WF1 : vm_wf d1),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_INF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (V_A F) c (to_bytes (d_prog d))),
    forall (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))),
    forall (SHB0 : shbase_ok psegs m),
    forall (SZV0 : shz0 psegs m (V_A F) 648),
    forall (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c)),
    forall (RVA : amem_rng (V_A F) 648),
    forall (RPA : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (VIMA : AddrAU.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (m1 : mem),
    forall (MU1 : munch [(sp - 64, sp)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (ST1 : stk psegs m1 (ac_lo F) (sp + -64)),
    forall (FR1 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m1 (wz 0)),
    forall (SHB1 : shbase_ok psegs m1),
    forall (DJF : ∀ A n : Z, A + n <= sp - 64 ∨ sp <= A → disjoint_from [(sp - 64, sp)] A n),
    forall (V1 : VAT psegs m1 (V_A F) c),
    forall (WFc : vmc_wf c),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))),
    forall (LOA : 0x7fff7f800000 <= sp - 64),
    forall (SZV1 : shz0 psegs m1 (V_A F) 648),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (SZOA : shz0 psegs m1 (sp + -64) 8),
    forall (NC1 : rw_cells psegs m1 (sp + -64) [C8 (wz 0)]),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (INHb : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := kb |} (LBa F LA LBL)),
    forall (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (WPG : CalleeF6a.win_shad_rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (RSS : ExecF.rng RNG (shadow_of (sp + -64)) 1),
    forall (y11 y12 y13 y14 y15 y16 y17 : word),
    forall (m2 : mem),
    forall (MU2 : munch [(V_A F + 16, V_A F + 24); (sp + -64, sp + -64 + 8); (sp + -64 - 64, sp + -64)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (PB2 : u8ro psegs m2 (mv_prog c) (to_bytes (d_prog d))),
    forall (ST2 : stk psegs m2 (ac_lo F) (sp + -64)),
    forall (NC2 : rw_cells psegs m2 (sp + -64) [C8 (wz 0)]),
    forall (SHB2 : shbase_ok psegs m2),
    forall (SZV2 : shz0 psegs m2 (V_A F) 648),
    forall (SZP2 : shz psegs m2 (mv_prog c) (mv_prog_len c)),
    forall (SZOA2 : shz0 psegs m2 (sp + -64) 8),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (MU02 : munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (VBAND : V_A F + 648 <= 0x7fff7000 ∨ 0x10007fff8000 <= V_A F),
    forall (SZ0K : ∀ m' : mem, munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m' → stk_shz0 psegs m' (ac_sp F) ARM_STACK_A),
    forall (LAD : ∀ b : ablk3, In b LA → disjoint_from [(sp - 128, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)),
    forall (FR2 : ∀ nw : word, rw_cells psegs m2 (sp + -64) [C8 nw] → A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 nw),
    forall (FRW2 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 (wz 0)),
    forall (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (WA : warmA F [(sp - 128, sp); (V_A F + 16, V_A F + 24)] []),
    forall (SI : scr_ivsA LA []),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv),
    forall (s2 : PStateA),
    forall (RNG2 : footprint),
    forall (FPLE2 : ITreeAU2.fp_le RNG RNG2),
    forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    forall (m3 : mem),
    forall (ZC : new_stream_siteA_r2.ZS.zsite_commonA AI glob_shzA F s s2 d1 LA LBL (sp + -64) m2 m3 errv),
    forall (VH3 : new_stream_siteA_r2.AS.vhull_okA RNG2 m3 (new_stream_siteA_r2.AS.V_A F)),
    forall (p : aptrA),
    forall (A : Z),
    forall (BR : ABase.ablock_range A (16 + 112)),
    forall (LIVE : new_stream_siteA_r2.DSt.d_live d1 + (16 + 112) <= 4194304),
    forall (V3 : new_stream_siteA_r2.VC.VAT psegs m3 (new_stream_siteA_r2.AS.V_A F) (new_stream_siteA_r2.VC.set_arena (set_pc c (u8_pc c)) A (new_stream_siteA_r2.VC.mv_live (set_pc c (u8_pc c)) + (16 + 112)))),
    let d2 : DS := A_zallocA.zgrantA d1 p (16 + 112) in
    forall (REL3 : new_stream_siteA_r2.VR.vm_rel hp (new_stream_siteA_r2.AS.ac_pay F) (new_stream_siteA_r2.AS.ac_cfg F) d2 (new_stream_siteA_r2.VC.set_arena (set_pc c (u8_pc c)) A (new_stream_siteA_r2.VC.mv_live (set_pc c (u8_pc c)) + (16 + 112)))),
    forall (WF3 : new_stream_siteA_r2.VR.vm_wf d2),
    forall (CH3 : new_stream_siteA_r2.VR.arena_chain psegs m3 A (new_stream_siteA_r2.DSt.d_arena d2) ((p, A, 16 + 112) :: LA)),
    forall (SCR3 : new_stream_siteA_r2.AS.scratch_okA m3 d2 ((p, A, 16 + 112) :: LA)),
    forall (HP3 : AHEAPa (new_stream_siteA_r2.AS.ac_L F) RNG2 (new_stream_siteA_r2.MA.psa_m s2) (new_stream_siteA_r2.MI.LBa F ((p, A, 16 + 112) :: LA) LBL) m3),
    forall (LR3 : LIB m3 d1 (new_stream_siteA_r2.AS.pws (set_pc c (u8_pc c))) LA LBL),
    let q : Z := A + 16 in
    forall (BLK3 : rw_cells psegs m3 q new_stream_siteA_r2.ns_streamA),
    forall (RA3 : ExecF.rng RNG2 A (16 + 112)),
    forall (RSA3 : ExecF.rng RNG2 (AsanEmbed.shad A) (AsanEmbed.shlen (16 + 112 + 7))),
    forall (MI3 : mem_inv psegs m3),
    forall (STA3 : stk psegs m3 (new_stream_siteA_r2.ZS.AS.ac_lo F) (new_stream_siteA_r2.ZS.AS.ac_sp F)),
    forall (ERR3 : rw_cells psegs m3 RERRNO_A [C4 errv]),
    forall (AUX3 : rauxv_okA m3 (new_stream_siteA_r2.ZS.AS.ac_ab F)),
    forall (SOE3 : new_stream_siteA_r2.ZS.MA.psa_so s2 = new_stream_siteA_r2.ZS.MA.psa_so s),
    forall (AEF3 : new_stream_siteA_r2.ZS.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1),
    forall (SO3 : stdout_file m3 (new_stream_siteA_r2.ZS.MA.psa_so s2)),
    forall (PAY3 : bytes_at psegs m3 (new_stream_siteA_r2.ZS.AS.ac_pay F) (to_bytes (new_stream_siteA_r2.ZS.DSt.d_prog d1))),
    forall (CFG3 : bytes_at psegs m3 (new_stream_siteA_r2.ZS.AS.ac_cfg F) (to_bytes (new_stream_siteA_r2.ZS.DSt.d_cfg d1))),
    forall (UP3 : new_stream_siteA_r2.ZS.AS.astdout_ptr_cells m3),
    forall (RT3 : RtCellsA.rt_cellsA m3),
    forall (SZ3 : stk_shz0 psegs m3 (new_stream_siteA_r2.ZS.AS.ac_sp F) new_stream_siteA_r2.ZS.AS.ARM_STACK_A),
    forall (SW3 : stk_shw psegs m3 (new_stream_siteA_r2.ZS.AS.ac_sp F) new_stream_siteA_r2.ZS.AS.ARM_STACK_A),
    forall (SZV3 : shz0 psegs m3 (new_stream_siteA_r2.ZS.AS.V_A F) new_stream_siteA_r2.ZS.AS.A_V_SIZE),
    forall (GS3 : glob_shzA m3),
    forall (FRK3 : ∀ (A0 : Z) (cs : list cell), rw_cells psegs m2 A0 cs → sp + -64 <= A0 → A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 → rw_cells psegs m3 A0 cs),
    forall (PR23 : new_stream_siteA_r2.ZS.AS.presFA AI F (new_stream_siteA_r2.ZS.AS.winVA F) m2 m3),
    forall (ZP3 : new_stream_siteA_r2.ZS.ZA.zpresA AI (new_stream_siteA_r2.ZS.MI.LBa F LA LBL) (sp + -64) (new_stream_siteA_r2.ZS.AS.V_A F) m2 m3),
    forall (HP2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m2),
    forall (PEN2m : PenvA.penvA_m m2),
    forall (PEN2r : PenvA.penvA_rng RNG),
    forall (FRW3 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m3 (wz 0)),
    forall (ST3 : stk psegs m3 (ac_lo F) (sp + -64)),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (WR03 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs m3 (wa a) ≠ None),
    let c2 : vmc := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) in
    forall (B1 : (u8DA d2).1 = u8_val c2 (to_bytes (d_prog d2))),
    forall (R4 : vm_rel hp (ac_pay F) (ac_cfg F) (u8DA d2).2 (set_pc c2 (u8_pc c2))),
    forall (W4 : vm_wf (u8DA d2).2),
    forall (K4 : AKitDefs.dkeepA d2 (u8DA d2).2),
    forall (B2 : (u8DA (u8DA d2).2).1 = u8_val (set_pc c2 (u8_pc c2)) (to_bytes (d_prog (u8DA d2).2))),
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) (u8DA (u8DA d2).2).2 (set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2))))),
    forall (W5 : vm_wf (u8DA (u8DA d2).2).2),
    forall (K5 : AKitDefs.dkeepA (u8DA d2).2 (u8DA (u8DA d2).2).2),
    forall (BK : AddrAU.img_hi <= A ∧ A + (16 + 112) <= 0x7fff7000 ∨ 0x10007fff8000 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (INQ : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 16 + 112 |} (LBa F ((p, A, 16 + 112) :: LA) LBL)),
    forall (SHQ : shz psegs m3 q 112),
    forall (RQ : ExecF.rng RNG2 q 112),
    forall (SZQ : shz0 psegs m3 q 112),
    forall (RQS : ExecF.rng RNG2 (shadow_of q) 14),
    forall (MU4 : munch [(q + 64, q + 88)] m3 m3),
    forall (WM4 : wmono psegs m3 m3),
    forall (MI4 : mem_inv psegs m3),
    forall (BLK4 : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (WFC3 : vmc_wf c2),
    forall (PRE3 : u8_pre (V_A F) c2 (to_bytes (d_prog d2))),
    forall (PB3 : u8ro psegs m3 (mv_prog c2) (to_bytes (d_prog d2))),
    forall (SHB3 : shbase_ok psegs m3),
    forall (SZV3' : shz0 psegs m3 (V_A F) 648),
    forall (SZP3 : shz psegs m3 (mv_prog c2) (mv_prog_len c2)),
    forall (RVA3 : amem_rng (V_A F) 648),
    forall (RPA3 : amem_rng (mv_prog c2) (mv_prog_len c2)),
    forall (VIMA3 : AddrAU.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (V4 : VAT psegs m3 (V_A F) c2),
    forall (PB4 : u8ro psegs m3 (mv_prog c2) (to_bytes (d_prog d2))),
    forall (SZV4 : shz0 psegs m3 (V_A F) 648),
    forall (PR3 : 0 <= mv_prog c2 ∧ mv_prog c2 + mv_prog_len c2 <= 2 ^ 47),
    forall (SZP4 : shz psegs m3 (mv_prog c2) (mv_prog_len c2)),
    forall (QR : 0 < q < 2 ^ 64),
    forall (PLQ : 0 < mv_prog_len c2),
    forall (L80 : ac_lo F + 80 <= sp),
    forall (VSPD : sp <= V_A F ∨ V_A F + VSIZE <= sp - 80),
    forall (PBQ : mv_prog c2 + mv_prog_len c2 <= ac_lo F),
    forall (m5 : mem),
    forall (z14 z15 : word),
    forall (MU5 : munch [(V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] m3 m5),
    forall (WM5 : wmono psegs m3 m5),
    forall (MI5 : mem_inv psegs m5),
    let c3 : vmc := A_wantinfWA.wiA_v2 c2 in
    forall (V5 : VAT psegs m5 (V_A F) c3),
    forall (PB5k : u8ro psegs m5 (mv_prog c2) (to_bytes (d_prog d2))),
    forall (ST5k : stk psegs m5 (ac_lo F) (sp + -64)),
    forall (SHB5k : shbase_ok psegs m5),
    forall (SZV5k : shz0 psegs m5 (V_A F) VSIZE),
    forall (SZP5k : shz psegs m5 (mv_prog c2) (mv_prog_len c2)),
    forall (KW3 : ∀ (mA mB : mem) (lo1 hi1 lo2 hi2 P0 : Z) (bs0 : list byte), u8ro psegs mA (shadow_of P0) bs0 → munch [(lo1, hi1); (lo2, hi2)] mA mB → 0 <= P0 → shadow_of P0 + Z.of_nat (length bs0) <= SHB + 2 ^ 44 → hi1 <= SHB ∨ SHB + 2 ^ 44 <= lo1 → hi2 <= SHB ∨ SHB + 2 ^ 44 <= lo2 → u8ro psegs mB (shadow_of P0) bs0),
    let wb : Z := A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2)) in
    forall (EWB : ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 d2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).1 = wb),
    let d3 : DS := (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).2 in
    forall (KB3 : d_blocks d3 = d_blocks d),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d),
    forall (KS3 : d_sched32 d3 = d_sched32 d),
    forall (KC3 : d_cfg d3 = d_cfg d),
    forall (KP3 : d_prog d3 = d_prog d),
    forall (KH3 : d_h d3 = d_h d),
    forall (KT3 : d_t d3 = d_t d),
    forall (KA3 : d_arena d3 = (p, 16 + 112) :: d_arena d),
    forall (KB32 : d_blocks d3 = d_blocks d2),
    forall (KN32 : d_alloc_n d3 = d_alloc_n d2),
    forall (KS32 : d_sched32 d3 = d_sched32 d2),
    forall (KC32 : d_cfg d3 = d_cfg d2),
    forall (KP32 : d_prog d3 = d_prog d2),
    forall (KH32 : d_h d3 = d_h d2),
    forall (KT32 : d_t d3 = d_t d2),
    forall (KA32 : d_arena d3 = d_arena d2),
    forall (ED3 : d3 = (u8DA (u8DA d2).2).2),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF5x : vm_wf d3),
    forall (MCC : ∀ (librep' : mem → DS → list Z → list ablk3 → list ablk3 → Prop) (F : actxA) (RNG RNG' : footprint) (d d' : DS) (s s' : PStateA) (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (sp : Z) (X : Z → Prop), actx_siteA F → MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv → ac_lo F <= sp → sp <= ac_sp F → AFpZone.fpk (ac_L F) RNG RNG' → (∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a → ¬ X a → m' (wa a) = m (wa a) ∧ (wview psegs m (wa a) ≠ None → wview psegs m' (wa a) ≠ None)) → A_pendGA.call_X_okA LA X → AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' → psa_so s' = psa_so s → aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' (ac_lo F) sp → vm_rel hp (ac_pay F) (ac_cfg F) d' c → vm_wf d' → d_arena d' = d_arena d → d_t d' = d_t d → d_prog d' = d_prog d → d_cfg d' = d_cfg d → librep' m' d' (pws c) LA (NL ++ LBL) → MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv),
    forall (OB : ∀ b : ablk3, In b (ac_lb F ++ LA ++ LBL) → (ab3_addr b + ab3_size b <= A ∨ A + (16 + 112) <= ab3_addr b) ∧ (ab3_addr b + ab3_size b <= V_A F ∨ V_A F + 648 <= ab3_addr b) ∧ ABase.AIMG_HI <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP),
    forall (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] m3 m5),
    forall (WM35 : wmono psegs m3 m5),
    forall (OUT35 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 LBL a ∨ in_ablk3 (lib_arenaA LA) a ∨ A_DSLC_LO <= a < A_DSLC_HI ∨ (∃ a' : Z, (in_ablk3 LBL a' ∨ in_ablk3 (lib_arenaA LA) a') ∧ a = shadow_of a') → outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] a),
    forall (HAo : Z → option Z),
    forall (LXo3 : librepAx srep_defA srep_infA trepA tfpA m3 d1 (new_stream_siteA_r2.AS.pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (LBRo : lbl_relA (d_blocks d1) LBL),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (LR4 : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL),
    forall (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv),
    forall (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d3 s2 m5 c3 ((p, A, 16 + 112) :: LA) LBL errv),
    forall (SDF : SREP_DEF_FRAME_A srep_defA),
    forall (SIF : SREP_INF_FRAME_A srep_infA),
    forall (SDM : SREP_DEF_MAP_A srep_defA),
    forall (SIM : SREP_INF_MAP_A srep_infA),
    forall (TRF : TREP_FRAME_A trepA tfpA),
    forall (TFP : TREP_FP_A trepA tfpA),
    forall (TRA : TREP_ARENA_A trepA tfpA),
    forall (TRC : TREP_CELLS_A trepA),
    forall (TRB : TREP_BEGIN_A trepA),
    forall (TRT : TREP_T_A trepA),
    forall (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d3 (pws c3) ((p, A, 16 + 112) :: LA) LBL HAo),
    forall (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d3 s2 m5 c3 ((p, A, 16 + 112) :: LA) LBL errv),
    forall (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (map to_ablock (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) m5),
    forall (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d3),
    forall (SO5 : stdout_file m5 (psa_so s2)),
    forall (STK5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (RTC5 : RtCellsA.rt_cellsA m5),
    forall (SZ05 : stk_shz0 psegs m5 (ac_sp F) ARM_STACK_A),
    forall (GLOB5 : glob_shzA m5),
    forall (VB5 : bytes_at psegs m5 A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (VS5 : ∃ vk : Z, u8ro psegs m5 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] ∧ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk ∧ 0 <= vk < 256),
    forall (CHO8 : ((A_hsiteA.choiceDA 8 d2).1 < 8)%N),
    forall (CHO5 : ((A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).1 < 5)%N),
    forall (WBOK : A_ir2Stmt.ir2_ok wb),
    forall (WBR : -15 <= wb <= 47),
    forall (NQ : nshz q 112 = 14%nat),
    forall (SZQ5 : shz0 psegs m5 q 112),
    forall (USP : bv_unsigned (wz (sp + -64)) = sp + -64),
    ∀ (a : option inflate_state * ZRet * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), (λ (a0 : option inflate_state * ZRet * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), A_i2wStmt.i2w_postA AI (wz A_wantinfWA.A_WI_RET_I2) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) (wz hn) (wz q) (wz (V_A F)) (wz wb) x20 (wz SHB) x22 x23 x24 x25 x26 x27 (ac_L F) RNG2 d3 s2 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) HAo (ac_lo F) q m5 a0 s'0 RNG'0 ms'0 ∧ A_zleafA.tleafA (zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, Inflate.inflateInit2_m ivar_16 hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} wb) d3 s2) (ITree.Exc.Ok (a0, s'0))) a s' RNG' ms' → implMDA RNG' ((let '(os, zr) := a.1 in znote psa_so set_so_psa (DslBytes.s "want_inf wb=" ++ sdecZ wb ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some st => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_INF (Some (ZO_inf (zr_strm zr) st)) (wb + WB_BIAS);; ret (Some (slot, wb + WB_BIAS, zr_strm zr, st)) else ret None | None => ret None end) a.2) s' (λ (r : option ZArmsGen.infh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ want_inf_siteA_r2.wiA_postA3 LIB hp AI glob_shzA F d m LA hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s'0 RNG'0 ms'0) ms'.
  Proof.
    intros F RNG d d1 EG s m c LA LBL errv hn x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2 IB3 ERR SPC MI
       STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR PLP ROOM RSV S1SP SZW SWW RA2 FRM0 sp FSZ HNSu MO0 A32 ALO
       ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS SP16 SPLO
       STL FSTKk ZH LO64 LOAT SPH64 REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT WFC PRE PB
       SHB0 SZV0 SZP0 RVA RPA VIMA PLP' m1 MU1 WM1 MI1 ST1 FR1 SHB1 DJF V1 WFc ALv VPv VBv PLv PCFEv FEPLv PPv SEPv
       BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MU2 WM2 MI2
       V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2 FRW2 STA2 WA SI MO2 s2 RNG2
       FPLE2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 p A BR LIVE V3 d2 REL3 WF3 CH3 SCR3 HP3 LR3 q BLK3
       RA3 RSA3 MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3 SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRW3
       ST3 PR03 WR03 c2 B1 R4 W4 K4 B2 R5 W5 K5 BK BN0 BTOP B16 INQ SHQ RQ SZQ RQS MU4 WM4 MI4 BLK4 LR3g MO3 PLP2 WFC3
       PRE3 PB3 SHB3 SZV3' SZP3 RVA3 RPA3 VIMA3 PLP3 BUFAP VQ QBAND V4 PB4 SZV4 PR3 SZP4 QR PLQ L80 VSPD PBQ m5 z14
       z15 MU5 WM5 MI5 c3 V5 PB5k ST5k SHB5k SZV5k SZP5k KW3 wb EWB d3 KB3 KN3 KS3 KC3 KP3 KH3 KT3 KA3 KB32 KN32 KS32
       KC32 KP32 KH32 KT32 KA32 ED3 REL5 WF5x MCC OB MU35 WM35 OUT35 HAo LXo3 LBRo HL4 LXo5 LR4 HP4 MO4 MO5 SDF SIF
       SDM SIM TRF TFP TRA TRC TRB TRT LX5 MO5h HP5 AEF5 SO5 STK5 RTC5 SZ05 GLOB5 VB5 VS5 CHO8 CHO5 WBOK WBR NQ SZQ5
       USP.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
        cbv beta. intros [[os zr] dI] sI RNGI msI [POST LEAFI]. cbv beta iota in POST.
        destruct POST as (FPLEI & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRI & fcI & mI & nb & NL
                          & -> & FRM0I & EDI & DAN & NBI & NBD & LBRI & HPI & SOI & AEFI & MII & RTI & STI & SZI & KEEPI & RCR
                          & RES).
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_I2)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_I2; cbn; lia).
        cbv beta iota delta [fst snd].
        fptr_as FPLE2 FPLEI FPLEt.
        rewrite USP in STI, SZI.
        (* what the call keeps for want_inf: the stack at and above its sp *)
        assert (KST : forall a, sp + -64 <= a < 2^47 ->
                  mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None)).
        { intros a Ha. apply KEEPI; [clear - Ha SPLO ALS ALO AL; lia| left; rewrite USP; exact Ha|].
          intros [X|X].
          - unfold fp_strmA, q in X. clear - X Ha BK ALO AL SPLO ALS. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
            clear - X Ha SPLO ALS ALO AL. lia. }
        
        assert (FRWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp mI (wz 0)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in *.
          assert (F5 : rw_cells psegs m5 (sp + -64) [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
          { eapply rw_cells_transport; [exact FRW3| exact MU35| exact WM35|]. cbn [disjoint_from cells_size csize Nat.add].
            unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
          cbn [cells_size csize Nat.add] in Hx.
          destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
        (* ==== s4 = rc; dsl_note(V, "want_inf wb=%d rc=%d\n", wb, rc) (A_wantinfWA.wi_noteA) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_noteA.
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia
                             | (rngkx FPLEt FSTKk) ]
             end.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        fold (wi_lineW wb (zr_rc zr)).
        (* ---- the arm-level preservation and the callers' writability through the hooks, the reads and the call ---- *)
        assert (NXA : forall a, (A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648
                                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
                       ~ aclientA AI F (winVA F) a).
        { intros a XA HC. unfold aclientA in HC.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in XA.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - clear - XA H1 BK VT ALO AL ALS. lia.
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & O2 & O3 & _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in O3. clear - XA Hr O1 O2 O3. lia.
          - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
              as (B0 & _ & BB).
            assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
            { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3) as ND.
              unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA; [exact ND| | exact Hb].
              apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
              apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INQ NE)
              as [DJ|DJ]; cbn in DJ;
              unfold winVA, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in NWa, B0;
              clear - XA Hr DJ NWa B0; lia.
          - destruct Hi as (iv & Hiv & Hr).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
            unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA. clear - XA Hr HI NA BK VIM. lia.
          - assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                            (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              Z.div_mod_to_equations. lia. }
            unfold SHB in SB. clear - XA SB BK VBAND. lia. }
        (* the both image: dsl_u8's frame below want_inf's is no client address either (NXA's cases, for the stack) *)
        assert (NXS : forall a, sp + -64 - 16 <= a < sp + -64 -> ~ aclientA AI F (winVA F) a).
        { intros a XA HC. unfold aclientA in HC.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - clear - XA H1 FSZ. lia.
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & O4).
            clear - XA Hr O4 ALO ALS SPLO. lia.
          - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
              as (B0 & _ & BB).
            clear - XA Hr BB ALO ALS SPLO. lia.
          - destruct Hi as (iv & Hiv & Hr).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. clear - XA Hr HI LOA. lia.
          - assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                            (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              Z.div_mod_to_equations. lia. }
            unfold SHB in SB. clear - XA SB LOA. lia. }
        assert (PR35 : presFA AI F (winVA F) m3 m5).
        { intros a Ha HC. split; [| apply WM35]. apply MU35. rewrite wa_unsigned by lia. cbn [outside].
          assert (N1 : ~ (A <= a < A + (16 + 112))) by (intros X; exact (NXA a (or_introl X) HC)).
          assert (N2 : ~ (V_A F <= a < V_A F + 648)) by (intros X; exact (NXA a (or_intror (or_introl X)) HC)).
          assert (N3 : ~ (sp + -64 - 16 <= a < sp + -64)) by (intros X; exact (NXS a X HC)).
          unfold q. clear - N1 N2 N3. repeat split; lia. }
        assert (PRI5 : presFA AI F (winVA F) m5 mI).
        { intros a Ha HC.
          assert (NXa : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.i2wX q a).
          { intros [X|X].
            - unfold fp_strmA, q in X. assert (XA : A <= a < A + (16 + 112)) by (clear - X; lia).
              exact (NXA a (or_introl XA) HC).
            - exact (NXA a (or_intror (or_intror X)) HC). }
          pose proof HC as HC'. unfold aclientA in HC'.
          destruct HC' as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - apply KEEPI; [exact Ha| left; rewrite USP; clear - H1 SPLO ALS FSZ; lia| exact NXa].
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists (to_ablock bq). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left; apply in_or_app; left; exact Hb.
            + destruct bq as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists bq. split; [apply in_or_app; right; exact Hb| exact Hr].
          - apply KEEPI; [exact Ha| right; left; exact Hi| exact NXa].
          - destruct Ha' as [X|(bq & Hb & Hr)].
            + apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
              split; [left; clear - X ALO AL ALS; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
            + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
              * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP5
                            (in_or_app _ _ _ (or_intror Hb)) HPI (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
                split; [exact E| intros _; exact W].
              * apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
                split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
                symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of. }
        assert (WR0I : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mI (wa a) <> None).
        { intros a Ha HB W. apply (WR03 a Ha HB) in W. apply WM35 in W.
          destruct HB as (b & Hb & Hr).
          assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
          pose proof (OB b Hb') as (O1 & _ & O3 & _).
          refine (proj2 (KEEPI a Ha _ _) W).
          - right; right; left. exists (to_ablock b). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left.
              apply in_app_or in Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb| apply in_or_app; right; right; exact Hb].
            + destruct b as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - intros [X|X].
            + unfold fp_strmA, q in X. clear - X Hr O1. lia.
            + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in O3. clear - X Hr O3. lia. }
        (* ---- the D-state: a read, the grant, two reads (grade 0), the call's tick (grade 1) ---- *)
        assert (MF03 : mfA 0 d d3).
        { pose proof (vw_cur _ WF1) as (_ & PCa & _). pose proof (vw_cur _ WF3) as (_ & PCb & _).
          pose proof (vw_cur _ W4) as (_ & PCc & _).
          assert (MFa : mfA 0 d d1) by (rewrite ED1; apply mfA_u8A0; exact PCFE).
          assert (MFb : mfA 0 d1 d2) by (apply mfA_zgrantW; exact PCa).
          assert (MFc : mfA 0 d2 (snd (u8DA d2))) by (apply mfA_u8A0; exact PCb).
          assert (MFd : mfA 0 (snd (u8DA d2)) d3) by (rewrite ED3; apply mfA_u8A0; exact PCc).
          change (mfA (0 + (0 + (0 + 0))) d d3).
          eapply mfA_transW; [exact MFa| eapply mfA_transW; [exact MFb| eapply mfA_transW; [exact MFc| exact MFd| lia| lia]
                                                            | lia| lia]| lia| lia]. }
        assert (OB3 : d_out_bytes d3 = d_out_bytes d).
        { pose proof MF03 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O _ _ _ _]. clear - O. lia. }
        assert (DI3 : dinv d3).
        { rewrite ED3. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]. }
        assert (AN3 : 0 <= d_alloc_n d3 /\ d_alloc_n d3 + 1 < 2^31).
        { pose proof (vw_alloc_n _ WF5x) as AN. pose proof ROOM as (_ & RM & _). rewrite KN3 in AN |- *.
          unfold ARM_TICKS_MAX in RM. clear - AN RM. lia. }
        pose proof (vw_cur _ WF5x) as (_ & PC3 & _).
        assert (LVM : forall HA m0 (e e' : DS) ps LA0 LBL0, librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA ->
                  d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e ->
                  librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA).
        { intros HA0 m0 e e' ps LA0 LBL0 H Eh Et Eb _.
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 e e' ps LA0 LBL0 HA0
                   H Eh Et Eb). }
        destruct os as [ist|].
        2: {
          (* ======== inflateInit2_ failed: the note at the library, return 0 ======== *)
          destruct RES as (RCN & -> & -> & FRZ & _).
          cbn [app] in EDI.
          assert (FI : d_arena dI = d_arena d3 /\ d_t dI = d_t d3 /\ d_prog dI = d_prog d3 /\ d_cfg dI = d_cfg d3
                       /\ d_h dI = d_h d3 /\ d_blocks dI = d_blocks d3) by (rewrite EDI; repeat split; reflexivity).
          destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
          assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) dI c3) by (rewrite EDI; exact REL5).
          assert (WFI : vm_wf dI) by (rewrite EDI; apply vm_wf_allocW; [exact WF5x| clear - DAN AN3; lia]).
          (* the invariant after the failed call (A_pendCloseA.plain_closeA_fpk), back at the library *)
          assert (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNGI dI sI mI c3
                          ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.plain_closeA_fpk
              with (d0 := d1) (d := d3) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -64).
            all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                       | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                       | exact ACI_BUFH | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                       | exact MO5h | exact LXo5 | idtac ].
            all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                       | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb
                       | (rewrite KT32; reflexivity) | (rewrite KH32; reflexivity) | (rewrite KB32; reflexivity)
                       | (rewrite <- app_assoc in HPI; exact HPI)
                       | lazymatch goal with
                         | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                         | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                         | |- _ <= ac_sp _ => clear - FSZ; lia
                         end
                       | idtac ].
            intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite USP, <- app_assoc; exact HC| exact NX]. }
          assert (MCI : MemInvAc LIB hp AI glob_shzA F RNGI dI sI mI c3).
          { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNGI dI sI mI c3)).
            exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. eapply minvo_swapW; [exact MOI|].
            pose proof MOI as (_ & _ & _ & _ & _ & _ & LRI & _). exists HAo. exact LRI. }
          assert (OBI : d_out_bytes dI = d_out_bytes d) by (rewrite EDI; exact OB3).
          (* ==== dsl_note at the library ==== *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (NOTE_L F RNGI dI sI mI c3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb
                      (wi_lineW wb (zr_rc zr))
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wb;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_FMT (sp + -64) []);
              [ exact AOK
              | fpAk FPLEt; [ exact FP]
              | exact MCI | exact SF0 | exact SF3
              | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; clear - SPLO; lia
              | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
              | clear - SP16; Z.div_mod_to_equations; lia
              | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
                clear - SPLO ALS ALO AL FSZ AAB AB47; lia
              | vm_compute; reflexivity
              | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app]; split; [| split; [| exact I]];
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA];
                (split; [clear - WBR RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32W])
              | unfold wi_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines.zline_want_inf; clear - WBR RCR; lia
              | vm_compute; reflexivity
              | apply wi_line_lenW
              | apply wi_line_bytesW
              | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
              | exact FRM0I ]. }
          cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
          destruct PON as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRM0N
                           & EdN & MCN & PRN & MUN & WMN & KPN).
          cbn [snd] in EdN. subst dN.
          rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE)
            by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE; cbn; lia).
          cbv beta iota.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
          destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN _ sN mN _) MCN) as (LAN & LBLN & errvN & MON).
          pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & STKN & _).
          (* the note keeps every byte at and above its sp *)
          assert (KN : forall A0 cs, rw_cells psegs mI A0 cs -> sp + -64 <= A0 -> rw_cells psegs mN A0 cs).
          { intros A0 cs RC HA0. pose proof (rw_cells_bound _ _ _ _ RC) as RB.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
            intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq;
              [apply KPN; clear - Hx HA0 RB; lia| apply WMN]. }
          assert (STN : stk psegs mN (ac_lo F) (sp + -64)).
          { destruct (stk_split psegs mN (ac_lo F) (sp + -64) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [S _].
            exact S. }
          assert (FRWN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp mN (wz 0)).
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in *. apply KN; [exact FRWI| clear - FSZ; lia]. }
          assert (RCN0 : bv_unsigned (wz (zr_rc zr)) <> 0).
          { rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). unfold Z_OK in RCN.
            clear - RCN RCR. Z.div_mod_to_equations. lia. }
          fptr_as FPLEt FPLEN FPLEtN.
          (* ==== rc != Z_OK: return 0 (A_wantinfWA.wi_rcbadA) ==== *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_rcbadA.
          all: lazymatch goal with
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
               | |- _ => first [ exact RCN0 | exact STN | exact FRWN | exact MIN
                               | (rngkx FPLEtN FSTKk)
                               | idtac ]
               end.
          all: try (clear - ALS SPLO; lia).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [fptr; [exact FPLEt| exact FPLEN]|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
          do 14 eexists. exists FRN, fcN, mN. eexists. exists 0.
          split; [subst sp; reflexivity|]. split; [exact FRM0N|]. split; [exact MCN|].
          assert (PR0N : presFA AI F (winVA F) m mN).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5| exact PRN]. }
          split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI); [exact PR0N| intros a Ha; left; exact Ha]|].
          assert (DII : dinv dI).
          { rewrite EDI. apply dinv_allocW; [exact DI3| clear - DAN AN3; lia|].
            eapply ids_ok_mono; [exact (di_ids _ DI3)| clear - DAN; lia]. }
          assert (PCI : d_pc dI <= d_fe dI) by (rewrite EDI; exact PC3).
          pose proof (wi_line_lenW wb (zr_rc zr)) as LLI.
          split.
          { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [clear - LLI; lia| | exact DII].
            rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
          split.
          { assert (MFI : mfA 1 d dI).
            { change (mfA (0 + 1) d dI). eapply mfA_transW; [exact MF03| | lia| lia].
              rewrite EDI. apply mfA_allocW; [exact PC3| clear - DAN; lia]. }
            assert (MFN : mfA 1 dI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)).
            { apply mfA_of_mfW.
              change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
                with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [clear - LLI; lia| exact PCI]. }
            eapply mfA_joinW; [exact MFI| exact MFN| apply vnote_alloc_nW| exact OBI]. }
          split; [intros a Ha HB W; apply WMN; exact (WR0I a Ha HB W)|].
          (* r2: the hn cell, untouched on this path, rides through V's window (A_hnslotA.hn_cell_keepA) *)
          destruct (HNSu tt) as [HN0|(HNE & (hv & HV0) & _ & HNT & HNB)].
          { split; [intros HNZ; exfalso; exact (HNZ HN0)|]. split; [intros HNZ; exfalso; exact (HNZ HN0)| reflexivity]. }
          assert (HNS1 : ac_sp F <= hn)
            by (rewrite HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia).
          split.
          { intros _. exists hv. split; [|exact I].
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
              [exact AOK| exact PR0N| exact HNS1| clear - HNB AB47; lia| exact HV0]. }
          (* r3: hn's shadow byte rides through V's window *)
          split; [intros _; exact (hn_shbyte_presW F m mN hn AOK PR0N HNS1 ltac:(clear - HNB AB47; lia))| reflexivity]. }
        (* ======== Z_OK: the new stream pends, the note at the pending library, dsl_hput, the return ======== *)
        destruct RES as (RCOK & PMd & SRd & HD0 & CAR0).
        (* LibRepA revision 8 (zlib 1.4): the new stream's requested pair is a legal one, and its wrap is its reqwrap
           (the model equation from the call's leaf; DU/ZtKeepQ) *)
        assert (CQW0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist).
        { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAFI) as (gI & EZLI).
          cbv beta in EZLI. cbn [fst] in EZLI.
          split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.iinit2_carq _ _ _ _ _ _ _ _ _ EZLI)
                 | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.iinit2_carw _ _ _ _ _ _ _ _ _ EZLI)]. }
        assert (FI : d_arena dI = d_arena d3 /\ d_t dI = d_t d3 /\ d_prog dI = d_prog d3 /\ d_cfg dI = d_cfg d3
                     /\ d_h dI = d_h d3 /\ d_blocks dI = nb ++ d_blocks d3) by (rewrite EDI; repeat split; reflexivity).
        destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
        assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) dI c3) by (rewrite EDI; exact REL5).
        assert (WFI : vm_wf dI) by (rewrite EDI; apply vm_wf_allocW; [exact WF5x| clear - DAN AN3; lia]).
        assert (FRESH : forall b x, In b (map fst nb) -> In x (d_blocks d3) -> fst x <> b).
        { intros b x Hb Hx E. pose proof (NBI b Hb) as Nb. pose proof (di_ids _ DI3) as [FB _].
          rewrite Forall_forall in FB. pose proof (FB x Hx) as Fx. rewrite E in Fx. clear - Nb Fx. lia. }
        (* the pending invariant (A_pendCloseA.pend_closeA_fpk) *)
        assert (MOP : MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_inf (zr_strm zr) ist) q
                                  (wb + WB_BIAS) nb)
                        hp AI glob_shzA F RNGI dI sI mI c3 ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.pend_closeA_fpk
            with (d0 := d1) (d := d3) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -64).
          all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                     | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                     | exact ACI_BUFH | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                     | exact MO5h | exact LXo5 | idtac ].
          all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                     | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb | exact LBRI | exact FRESH
                     | exact PMd | exact SRd | reflexivity
                     | (rewrite KT32; reflexivity) | (rewrite KH32; reflexivity) | (rewrite KB32; reflexivity)
                     | (rewrite <- app_assoc in HPI; exact HPI)
                     | lazymatch goal with
                       | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                       | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                       | |- _ <= ac_sp _ => clear - FSZ; lia
                       | |- zt_slot_okA _ _ => unfold zt_slot_okA; cbn [h_p A_hsiteS.hput_eA]; split; [left; exact HD0| exact (conj CAR0 CQW0)]
                       end
                     | idtac ].
          - intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite USP, <- app_assoc; exact HC| exact NX].
          - unfold A_hputLS.srep_ofA, ab3_addr. cbn [fst snd]. apply SRINF. exact SRd. }
        assert (OBI : d_out_bytes dI = d_out_bytes d) by (rewrite EDI; exact OB3).
        (* ==== dsl_note at the pending library (opened) ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE_P (ZO_inf (zr_strm zr) ist) q (wb + WB_BIAS) nb F RNGI dI sI mI c3 ((p, A, 16 + 112) :: LA) (NL ++ LBL)
                    errv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb
                    (wi_lineW wb (zr_rc zr))
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wb;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_FMT (sp + -64) []);
            [ exact AOK
            | fpAk FPLEt; [ exact FP]
            | exact MOP | exact SF0 | exact SF3
            | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; clear - SPLO; lia
            | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
            | clear - SP16; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
              clear - SPLO ALS ALO AL FSZ AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app]; split; [| split; [| exact I]];
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA];
              (split; [clear - WBR RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32W])
            | unfold wi_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines.zline_want_inf; clear - WBR RCR; lia
            | vm_compute; reflexivity
            | apply wi_line_lenW
            | apply wi_line_bytesW
            | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
            | exact FRM0I ]. }
        cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
        destruct PON as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRM0N
                         & EdN & MON & PRN & MUN & WMN & KPN).
        cbn [snd] in EdN. subst dN.
        set (dN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI) in *.
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE; cbn; lia).
        cbv beta iota. rewrite RCOK. change (Z_OK =? Z_OK) with true. cbv iota.
        fptr_as FPLEt FPLEN FPLEtN.
        pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & STKN & _).
        assert (KN : forall A0 cs, rw_cells psegs mI A0 cs -> sp + -64 <= A0 -> rw_cells psegs mN A0 cs).
        { intros A0 cs RC HA0. pose proof (rw_cells_bound _ _ _ _ RC) as RB.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
          intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq;
            [apply KPN; clear - Hx HA0 RB; lia| apply WMN]. }
        (* the D-state through the note *)
        assert (DII : dinv dI).
        { rewrite EDI. apply dinv_allocW; [exact DI3| clear - DAN AN3; lia|].
          eapply ids_ok_growW; [exact (di_ids _ DI3)| exact NBI| exact NBD| clear - DAN; lia]. }
        assert (PCI : d_pc dI <= d_fe dI) by (rewrite EDI; exact PC3).
        pose proof (wi_line_lenW wb (zr_rc zr)) as LLI.
        assert (MFI : mfA 1 d dI).
        { change (mfA (0 + 1) d dI). eapply mfA_transW; [exact MF03| | lia| lia].
          rewrite EDI. apply mfA_allocW; [exact PC3| clear - DAN; lia]. }
        assert (MFN : mfA 1 dI dN).
        { apply mfA_of_mfW. unfold dN.
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
            with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [clear - LLI; lia| exact PCI]. }
        assert (MFdN : mfA 1 d dN) by (eapply mfA_joinW; [exact MFI| exact MFN| apply vnote_alloc_nW| exact OBI]).
        assert (DIN : dinv dN).
        { unfold dN. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
            with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [clear - LLI; lia| | exact DII].
          rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
        pose proof MFdN as [MFp _ _ MFfe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MFpc _ _ _ _ _].
        assert (PCN : d_pc dN <= d_fe dN) by (clear - MFpc MFfe; lia).
        (* the stack from want_inf's sp up: want_inf's frame, then the arm's *)
        set (WF8 := [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in *.
        
        assert (FRWN : rw_cells psegs mN (sp + -64) WF8).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in FRWI. apply KN; [exact FRWI| clear - FSZ; lia]. }
        
        (* ==== rc = Z_OK: n = wb + 64; dsl_hput(V, K_INF, q, n) (A_wantinfWA.wi_putA, A_hputLS.hput_siteLA_stmt) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_putA.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.hput_siteLA_stmt in HPUTL.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (HPUTL F RNGN _ _ _ _ _ _ _ _ _ _ _ _ (sp + -64) WF8);
            [ exact AOK
            | fpAk FPLEtN; [ exact FP]
            | exact MON | exact DIN
            | rewrite (mfa_prog _ _ _ MFdN); exact PLP
            | exact FRWN
            | unfold WF8; cbn [cells_size csize Nat.add]; clear - FSZ; lia
            | clear - SP16; Z.div_mod_to_equations; lia
            | unfold ARM_STACK_A, KILL_STACK_A; clear - SPLO; lia
            | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]
            | unfold WB_BIAS; clear - WBR; lia
            | vm_compute; reflexivity
            | exact FRM0N ]. }
        cbv beta. intros [slot dH] sH RNGH msH (FPLEH & POH).
        destruct POH as (raH & h0 & h1 & h2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & h3 & h4 & h5 & h6 & FRH & fcH & mH & dk & cH
                         & -> & FRM0H & MCH & FRMH & PRH & ESL & KFR & DIK & EdH & DIH & SLT & PWS & WRH).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HPUT)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HPUT; cbn; lia).
        (* ---- what every return needs: the invariant opened at mH, the frames, the preservation, the D-state ---- *)
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGH dH sH mH cH) MCH) as (LAH & LBLH & errvH & MOH).
        pose proof MOH as (VH & RELH & WFH & CHH & SCRH & HPH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H & ERRH
                           & SPCH & MIH & STKH & AUXH & RTH & SZ0H & SWH & SZVH & GSH & VHUH & PENH).
        assert (STH : stk psegs mH (ac_lo F) (sp + -64)).
        { destruct (stk_split psegs mH (ac_lo F) (sp + -64) (ac_sp F) STKH ltac:(clear - SPLO ALS FSZ; lia)) as [S _].
          exact S. }
        rename FRMH into FRWH.   (* r2: dsl_hput gave back want_inf's frame only *)
        fptr_as FPLEtN FPLEH FPLEtH.
        assert (PRH0 : presFA AI F (winVA F) m mH).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRN| exact PRH]. }
        assert (WRH0 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mH (wa a) <> None).
        { intros a Ha HB W. apply (WRH a Ha); [| apply WMN; exact (WR0I a Ha HB W)].
          destruct HB as (b & Hb & Hr). exists b. split; [| exact Hr].
          apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb]. }
        assert (MFH : mfA 1 d dH).
        { rewrite EdH. change 1 with (1 + 0). eapply mfA_transW; [exact MFdN| | lia| lia].
          eapply mfA_hputW; [exact KFR| exact PCN]. }
        assert (HEH : nthN slot (d_h dH) h_empty
                      = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist); h_n := wb + WB_BIAS |}).
        { rewrite EdH. cbn [d_h sd_h]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
          pose proof (vw_h_len _ (di_wf _ DIK)) as HL. clear - HL SLT. lia. }
        assert (Q0 : 0 < q < 2^64) by (unfold q; clear - BK AH; lia).
        assert (NR : 0 <= wb + WB_BIAS < 2^64) by (unfold WB_BIAS; clear - WBR; lia).
        destruct (HNSu tt) as [HN0|HNS].
        * (* ======== hn = NULL: return q (A_wantinfWA.wi_put0A) ======== *)
          subst hn.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_put0A.
          all: lazymatch goal with
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
               | |- _ => first [ reflexivity | exact STH | exact FRWH | exact MIH
                               | (rngkx FPLEtH FSTKk)
                               | idtac ]
               end.
          all: try (clear - ALS SPLO; lia).
          all: try (unfold zu64; clear - SP16; lia).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
          do 14 eexists. exists FRH, fcH, mH, cH, q.
          split; [subst sp; reflexivity|]. split; [exact FRM0H|]. split; [exact MCH|].
          split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI); [exact PRH0| intros a Ha; left; exact Ha]|].
          split; [exact DIH|]. split; [exact MFH|]. split; [exact WRH0|].
          (* r2: the hn cell clause holds vacuously (hn = NULL) *)
          split; [intros HNZ; exfalso; exact (HNZ eq_refl)|].
          split; [intros HNZ; exfalso; exact (HNZ eq_refl)|].
          split; [exact Q0|]. split; [exact SLT|]. split; [exact NR|].
          split; [exact HEH| exact PWS].
        * (* ======== r2: hn = the scratch word s1 + A_SCR4 ABOVE the call's sp: *hn = n, return q
             (A_wantinfWA.wi_putNA); the store is closed by A_hnslotA (         ) ======== *)
          destruct HNS as (HNE & (hv & HV0) & SZH0 & HNT & HNB).
          assert (HNS1 : sp <= hn)
            by (rewrite FSZ, HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia).
          assert (HNZ : hn <> 0) by (clear - HNS1 FSZ ALS ALO AL; lia).
          assert (HN8 : hn mod 8 = 0)
            by (rewrite HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4;
                clear - A32; Z.div_mod_to_equations; lia).
          (* the cell and its shadow byte at mH: both ride through V's window from m (A_hnslotA) *)
          assert (HVH : rw_cells psegs mH hn [C8 hv]).
          { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
              [exact AOK| exact PRH0| clear - HNS1 FSZ; lia| clear - HNB AB47; lia| exact HV0]. }
          assert (SZHH : shz0 psegs mH hn 8).
          { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_sh_ofA m hn
                          ltac:(clear - HNS1 FSZ ALS ALO AL; lia) HN8 SZH0) as S0.
            assert (S1 : u8ro psegs mH (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0]).
            { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_sh_keepA AI);
                [exact AOK| exact PRH0| clear - HNS1 FSZ; lia| clear - HNB AB47; lia| exact S0]. }
            unfold shz0. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_nshz8 hn)
              by (clear - HNS1 FSZ HN8 ALS ALO AL; lia).
            exact S1. }
          assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGH hn 8).
          { rngk_sub FPLEtH FSTK; [ clear - HNS1 FSZ ALS; lia| ].
            clear - HNT. lia. }
          assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGH (shadow_of hn) 1).
          { rngk_sub FPLEtH FSTKS; [ |];
              unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
              clear - HNS1 HNT FSZ SPLO ALS ALO AL TOP; Z.div_mod_to_equations; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_putNA.
          all: lazymatch goal with
               | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
               | |- _ => first [ exact HNZ | exact HN8 | exact SZHH | exact RHN | exact RHS | exact STH | exact FRWH | exact MIH
                               | exact HVH
                               | (rngkx FPLEtH FSTKk)
                               | idtac ]
               end.
          all: try (clear - HNS1; lia).
          all: try (clear - HNB AB47; lia).
          all: try (clear - ALS SPLO; lia).
          all: try (unfold zu64; clear - HNS1 HNB AB47 FSZ SPLO ALS ALO AL; lia).
          all: try (clear - ALO; lia).
          intros mS MUS WMS MIS HCS.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
          exists h0, h1, h2, g1, g2, g3, g4, g5, g6, g7, h3, h4, h5, h6, FRH, fcH, mS, cH, q.
          split; [subst sp; reflexivity|]. split; [exact FRM0H|].
          (* the invariant across the store above ac_sp F (A_hnslotA.minvc_hnA), from the hput post's closed MCH *)
          split.
          { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvc_hnA LIB hp AI glob_shzA
                      (ll_frameA _ _ LAWS) GS_FRAME);
              [exact AOK| exact MCH| exact MUS| exact WMS| exact MIS| clear - HNS1 FSZ; lia| exact HNB]. }
          (* the window: V up to mH, V \/ the hn word across the store (A_hnslotA.presFA_hnA) *)
          split.
          { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans AI).
            - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI); [exact PRH0|].
              intros a Ha; left; exact Ha.
            - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
                [exact AOK| exact HPH| exact MUS| exact WMS| clear - HNS1 FSZ; lia| clear - HNB AB47; lia]. }
          split; [exact DIH|]. split; [exact MFH|].
          split; [intros a Ha HB W; apply WMS; exact (WRH0 a Ha HB W)|].
          (* the hn cell holds n = wb + WB_BIAS *)
          split; [intros _; exists (wz (wb + WB_BIAS)); split; [exact HCS| reflexivity]|].
          (* r3: hn's shadow byte, through the stretches (PRH0) and the store (MUS) *)
          split.
          { intros _.
            destruct (hn_shbyte_presW F m mH hn AOK PRH0 ltac:(clear - HNS1 FSZ; lia) ltac:(clear - HNB AB47; lia)) as [ES1 WS1].
            destruct (hn_shbyte_storeW mH mS hn MUS WMS ltac:(clear - HNS1 FSZ ALS ALO AL; unfold HIGHMEM_LO; lia)
                        ltac:(clear - HNB AB47; lia)) as [ES2 WS2].
            split; [congruence| intros X; apply WS2, WS1, X]. }
          split; [exact Q0|]. split; [exact SLT|]. split; [exact NR|].
          split; [exact HEH| exact PWS].
  Qed.

  (** the case dsl_hget finds none: create one (refused / rcbad / put0 / putN) *)
  Lemma wi_missW : forall F RNG d, fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) = None -> wi_bodyW F RNG d.
  Proof.
    intros F RNG d HC0. unfold wi_bodyW.
    intros s m c LA LBL errv hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR PLP ROOM RSV S1SP SZW SWW HNS0 RA2 FRM0.
    (* r2: the call sp is ac_sp F (= s1, arm_stmtA's premise); it is named sp, as in the 11-15 text, with FSZ : sp = ac_sp F
       (11-15: sp + |caller frame| = ac_sp F; the caller frame cells flo ++ C8 hv0 :: fhi are gone on r2) *)
    remember (ac_sp F) as sp eqn:FSZ in |- *.
    (* the hn premise under a unit binder (         's speed note: a bare disjunction slows unrelated lias), opened only
       at the hn branches *)
    pose proof (fun _ : unit => HNS0) as HNSu. clear HNS0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the 11-15 premises' r2 forms: sp mod 16, the room below sp for want_inf's chain *)
    assert (SP16 : sp mod 16 = 0) by (rewrite FSZ; clear - A32; Z.div_mod_to_equations; lia).
    assert (SPLO : ac_sp F - ARM_STACK_A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A <= sp)
      by (rewrite FSZ; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    (* the stack below the call's sp, and its footprint *)
    assert (STL : stk psegs m (ac_lo F) sp) by (rewrite FSZ; exact STK).
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* r2 speed (    ): the walk lemmas' Section premises (A_wantinfWA HvA / Hhn / LO / LOA / SPH), once *)
    assert (ZH : zu64 hn).
    { unfold zu64. destruct (HNSu tt) as [->|(HNE & _ & _ & HNT & HNB)]; [lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in HNE. clear - HNE S1SP HNB AB47 ALS ALO AL. lia. }
    assert (LO64 : ac_lo F + 64 <= sp) by (clear - FSZ SPLO ALS; lia).
    assert (LOAT : ATOP <= ac_lo F) by (clear - ALO; lia).
    assert (SPH64 : sp <= 2^64) by (clear - FSZ AAB AB47; lia).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_infA, ZArmsGen.want_inf.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget Lz K_INF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_INF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* ==== want_inf's prologue (A_wantinfWA.wi_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 FR1 SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_inf's frame *)
    assert (DJF : forall A n, A + n <= sp - 64 \/ sp <= A -> disjoint_from [(sp - 64, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 0x7fff7f800000 <= sp - 64) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply nshz_smallW; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply u8ro_shadow_keepW; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_smallW (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -64) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply nshz_smallW; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -64) [C8 (wz 0)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in FR1.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. exact (proj1 FR1). }
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -64)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, K_INF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetAW.dsl_hget_specA RNG (sp + -64) (V_A F) (sp + -64) (wz 0) c
                (to_bytes (d_prog d)) K_INF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      all: first [ (unfold K_INF; lia) | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia) | lia
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET; cbn; lia).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply mfA_u8A; exact PCFE).
    (* memory so far: want_inf's frame and the slot below it, V's pc word *)
    assert (MU02 : munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 128, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { intros m' MU'. unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU'|].
      rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 128, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_inf's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -64) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 nw).
    { intros nw NW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in *.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      change [C8 nw; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 nw] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app. split; [exact NW|].
      eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
      cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_INF stream in [slot] ======== *)
      exfalso. discriminate HC0.
    - (* ======== miss: create one ======== *)
      rewrite HG in NC2. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_n] in NC2 |- *. rewrite HG. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p].
      destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
      (* the opened invariant at dsl_zalloc's call: memory m2, the D-state d1, V's cells after the read *)
      pose proof (FR2 _ NC2) as FRW2.
      assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in FRW2.
        pose proof (stk_release psegs m2 (ac_lo F) (sp + -64) _ ST2 FRW2 ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        rewrite <- FSZ. exact X. }
      assert (WA : warmA F [(sp - 128, sp); (V_A F + 16, V_A F + 24)] []).
      { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
        right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv).
      { eapply minvo_closeW; [exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| |
                               exact (SZ0K m2 MU02)| | exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KAr
                             | exact KH| exact KT| exact KBl| exact KPg| exact KCf| exact KSc| exact KAn].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
      (* ==== not found: new_stream(V) (A_wantinfWA.wi_missA, then        's A_newstreamSA.new_stream_siteA: the both
         code calls new_stream where the ASan code calls dsl_zalloc(V, 112) and stores the three hooks inline) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_missA.
      all: lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
           | |- _ => first [ assumption | (unfold zu64; lia) | lia ]
           end.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply new_stream_siteA_r2.
        all: first [ exact MSETF | exact (ll_frameA _ _ LAWS) | exact (ll_arenaA _ _ LAWS) | exact (ll_fa_readyA _ _ LAWS)
                   | exact GS_FRAME
                   | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE
                   | exact ACI_BUF | exact AOK | exact FP | exact MO2 | exact RSV | exact ST2 | idtac ].
        all: unfold
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *.
        all: first [ lia | idtac ].
        pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in *.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
        exact S2. }
      cbv beta. intros [ok d2] s2 RNG2 ms3 [FPLE2 PO2].
      destruct PO2 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
      pose proof ZC as (MI3 & STA3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                        & FRK3 & PR23 & ZP3).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & (PEN2m & PEN2r)).
      rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NEW)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.A_WI_RET_NEW; cbn; lia).
      (* the frames ride through the allocator (they lie at or above its call's sp) *)
      
      assert (FRW3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m3 (wz 0)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_frameA in *. apply (FRK3 _ _ FRW2).
        - lia.
        - cbn [cells_size csize Nat.add]. lia. }
      destruct (stk_split psegs m3 (ac_lo F) (sp + -64) (ac_sp F) STA3 ltac:(lia)) as [ST3 _].
      (* the arm-level preservation and the callers' writability up to here *)
      assert (PR03 : presFA AI F (winVA F) m m3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR23].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
      assert (WR03 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                       wview psegs m3 (wa a) <> None).
      { intros a Ha (b & Hb & Hr) W. apply WM02 in W.
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -64) m2 m3
                        AOK HP2 ZP3 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
        exact W. }
      (* penvA through the allocator (A_ksiteA.penvA_m_zkeepA) *)
      destruct ok; cbn [negb].
      + (* ======== granted: the create path ======== *)
        destruct CASE as (p & A & -> & -> & BR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BLK3 & RA3 & RSA3).
        set (c2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
        set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112)) in *.
        (* the model's two choices: dsl_u8 reads (A_hsiteA.u8_simA) *)
        cbv beta iota delta [negb].
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 8)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 5)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d2 c2 REL3 WF3)
          as (B1 & R4 & W4 & K4).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) _ _ R4 W4)
          as (B2 & R5 & W5 & K5).
        (* the fresh z_stream q = A + 16 in the granted block *)
        set (q := A + 16) in *.
        pose proof BR as (BK & BN0 & BTOP & B16).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
        assert (INQ : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
        { apply in_or_app. left. apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG2 (psa_m s2)
                    (LBa F ((p, A, 16 + 112) :: LA) LBL) m3 p A (16 + 112) q 112 HP3 INQ ltac:(unfold q; lia)
                    ltac:(unfold q; lia) ltac:(lia)) as (SHQ & _ & RQ & _).
        assert (SZQ : shz0 psegs m3 q 112) by (apply shz_al_shz0W; [unfold q; lia| lia| unfold q; Z.div_mod_to_equations; lia| exact SHQ]).
        assert (RQS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) 14).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSA3| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB, q;
            rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        (* ==== the hooks: new_stream has stored them (the payload BLK3 is A_newstreamSA.ns_streamA); there is no
           machine step here, so the ASan text's memory after the hook stores is m3 itself ==== *)
        pose proof (munch_refl [(q + 64, q + 88)] m3) as MU4. pose proof (wmono_refl psegs m3) as WM4.
        pose proof MI3 as MI4.
        assert (BLK4 : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrAU.f_fa_zalloc_hook);
                                              C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)])
          by exact BLK3.
        (* the opened invariant after the grant (m3, d2, c2, the grown arena) *)
        assert (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { apply (ll_arenaA _ _ LAWS m3 d2 (pws c2) LA LBL d1 p A (16 + 112)); try reflexivity. exact LR3. }
        assert (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3g|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          assert (EP2 : d_prog d2 = d_prog d) by exact KPg. assert (EC2 : d_cfg d2 = d_cfg d) by exact KCf.
          rewrite EBUF, EP2, EC2. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        (* the reads' premises at m3 (ArmReadA.rd_pre_ofA), then through the hooks' stores *)
        assert (PLP2 : 0 < zlength (d_prog d2)) by (change (d_prog d2) with (d_prog d1); rewrite KPg; exact PLP).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 AOK
                    (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO3))) PLP2)
          as (WFC3 & PRE3 & PB3 & SHB3 & SZV3' & SZP3 & RVA3 & RPA3 & VIMA3 & PLP3).
        assert (BUFAP : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= A \/ A + (16 + 112) <= ab3_addr (ac_buf F)).
        { pose proof (blk_apart_newW (ac_L F) RNG2 (psa_m s2) m3 (ac_lb F) (LA ++ LBL) (ac_fk F) (ac_buf F) (p, A, 16 + 112)
                        HP3 INB) as X. exact X. }
        rewrite EBUF in BUFAP. unfold ab3_addr, ab3_size in BUFAP. cbn [fst snd] in BUFAP.
        assert (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F).
        { destruct VFK as (cf & INF & VSZ).
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INQ INF'
                      ltac:(discriminate)) as [DJ|DJ]; cbn in DJ; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
        assert (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64) by (unfold q, SHB; lia).
        unfold VSIZE in *.
        assert (V4 : VAT psegs m3 (V_A F) c2).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
          cbn [disjoint_from]. unfold VSIZE. split; [unfold q; lia| exact I]. }
        assert (PB4 : u8ro psegs m3 (mv_prog c2) (to_bytes (d_prog d2))).
        { eapply u8ro_transport; [exact PB3| exact MU4|]. cbn [disjoint_from]. split; [| exact I].
          unfold to_bytes. rewrite length_map. change (d_prog d2) with (d_prog d1). change (mv_prog c2) with (mv_prog c).
          rewrite KPg, E1. unfold zlength in *. unfold q. clear - BUFAP IB1 IB2 IB3 E1 E2. lia. }
        assert (SZV4 : shz0 psegs m3 (V_A F) 648).
        { unfold shz0 in *. eapply u8ro_shadow_keepW2; [exact SZV3'| exact MU4| lia| | exact QBAND].
          rewrite repeat_length. apply shadow_end_bandW; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; clear - RVA; lia. }
        assert (PR3 : 0 <= mv_prog c2 /\ mv_prog c2 + mv_prog_len c2 <= 2 ^ 47)
          by (unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia).
        assert (SZP4 : shz psegs m3 (mv_prog c2) (mv_prog_len c2)).
        { destruct SZP3 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
          eapply u8ro_shadow_keepW2; [exact SZU0| exact MU4| lia| | exact QBAND].
          unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
          pose proof (nshz_pos (mv_prog c2) (mv_prog_len c2) ltac:(lia) ltac:(lia)) as NP.
          pose proof (shadow_end_bandW (mv_prog c2) (mv_prog_len c2) ltac:(lia) ltac:(lia) ltac:(lia)) as SE.
          clear - NP SE. lia. }
        (* ==== the two choices (A_wantinfWA.wi_choiceA: on the both image two dsl_u8 CALLS at sp - 64, so the lemma
           takes the free stack below want_inf's frame and the shadow base, and hands them on), to inflateInit2_'s
           entry ==== *)
        (* r2 speed (    ): wi_choiceA's arithmetic premises named first, so the list below closes them by assumption *)
        assert (QR : 0 < q < 2^64) by (unfold q; clear - BK BTOP AH; lia).
        assert (PLQ : 0 < mv_prog_len c2)
          by (change (mv_prog_len c2) with (mv_prog_len c); clear - E2 PLP; unfold zlength in *; lia).
        assert (L80 : ac_lo F + 80 <= sp) by (clear - FSZ SPLO ALS; lia).
        assert (VSPD : sp <= V_A F \/ V_A F + VSIZE <= sp - 80) by (right; unfold VSIZE; clear - VT FSZ SPLO ALS ALO AL; lia).
        assert (PBQ : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
          by (change (mv_prog c2) with (mv_prog c); change (mv_prog_len c2) with (mv_prog_len c); clear - PBLO ALO AL; lia).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_choiceA with (v := c2) (q := q) (lo := ac_lo F).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, _ => idtac
             | |- _ => first [ exact V4 | exact PB4 | exact MI4 | exact PRE3 | exact PLP3 | exact SZV4 | exact SZP4
                             | exact RVA | exact RPA3 | exact VIMA
                             | (rngk FPLE2; [ assumption])
                             | (rngkx FPLE2 FSTKk)
                             | assumption | (unfold zu64; lia) | lia | exact ST3 | exact SHB3 | (unfold q; lia)
                             | (unfold VSIZE; lia)
                             | (change (mv_prog c2) with (mv_prog c); change (mv_prog_len c2) with (mv_prog_len c); lia)
                             | idtac ]
             end.
        intros m5 z14 z15 MU5 WM5 MI5 V5 PB5k ST5k SHB5k SZV5k SZP5k.
        (* u8ro_shadow_keepW2 for a step with TWO windows (the choices' store in V and dsl_u8's frame on the stack) *)
        pose proof u8ro_shadow_keepW3 as KW3.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        (* the model's window bits = the machine's (B1 / B2, N vs Z mod) *)
        assert (EWB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of
                        (8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d2)))
                        (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5
                                (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d2))))
                      = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2))).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wiA_wb.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [fst snd] in B1, R4, W4, K4 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [fst snd] in B2 |- *.
          rewrite EU2 in B2. cbn [fst] in B2.
          assert (PD : d_prog d2' = d_prog d2) by (destruct K4 as (KK & _); exact KK).
          rewrite PD in B2. rewrite <- B1, <- B2.
          pose proof (u8_val_range c2 (to_bytes (d_prog d2))) as BR1. rewrite <- B1 in BR1.
          pose proof (u8_val_range (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2))) as BR2. rewrite <- B2 in BR2.
          change (8 =? 0)%N with false. change (5 =? 0)%N with false. cbn iota.
          rewrite N2Z.inj_mod. rewrite Z2N.id by lia. change 5%N with (Z.to_N 5).
          rewrite <- Z2N.inj_mod by lia. reflexivity. }
        (* the D-state at inflateInit2_'s call: d2 after the two reads *)
        set (d3 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5
                          (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d2)))) in *.
        assert (KD3 : d_blocks d3 = d_blocks d /\ d_alloc_n d3 = d_alloc_n d /\ d_sched32 d3 = d_sched32 d
                      /\ d_cfg d3 = d_cfg d /\ d_prog d3 = d_prog d /\ d_h d3 = d_h d /\ d_t d3 = d_t d
                      /\ d_arena d3 = (p, 16 + 112) :: d_arena d).
        { unfold d3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [snd] in K4, K5 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [snd] in K5 |- *.
          destruct K4 as (P4 & C4 & _ & H4 & T4 & Ar4 & Bl4 & S4 & N4 & _).
          destruct K5 as (P5 & C5 & _ & H5 & T5 & Ar5 & Bl5 & S5 & N5 & _).
          rewrite P5, C5, H5, T5, Ar5, Bl5, S5, N5, P4, C4, H4, T4, Ar4, Bl4, S4, N4.
          unfold d2. cbn. rewrite KBl, KAn, KSc, KCf, KPg, KH, KT, KAr. repeat split; reflexivity. }
        destruct KD3 as (KB3 & KN3 & KS3 & KC3 & KP3 & KH3 & KT3 & KA3).
        (* d3 against d2: the two reads move only the program counter *)
        assert (KD32 : d_blocks d3 = d_blocks d2 /\ d_alloc_n d3 = d_alloc_n d2 /\ d_sched32 d3 = d_sched32 d2
                       /\ d_cfg d3 = d_cfg d2 /\ d_prog d3 = d_prog d2 /\ d_h d3 = d_h d2 /\ d_t d3 = d_t d2
                       /\ d_arena d3 = d_arena d2).
        { unfold d3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [snd] in K4, K5 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [snd] in K5 |- *.
          destruct K4 as (P4 & C4 & _ & H4 & T4 & Ar4 & Bl4 & S4 & N4 & _).
          destruct K5 as (P5 & C5 & _ & H5 & T5 & Ar5 & Bl5 & S5 & N5 & _).
          rewrite P5, C5, H5, T5, Ar5, Bl5, S5, N5, P4, C4, H4, T4, Ar4, Bl4, S4, N4. repeat split; reflexivity. }
        destruct KD32 as (KB32 & KN32 & KS32 & KC32 & KP32 & KH32 & KT32 & KA32).
        set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wiA_v2 c2) in *.
        assert (ED3 : d3 = snd (u8DA (snd (u8DA d2)))) by (unfold d3; rewrite !choiceDA_sndW; reflexivity).
        assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (rewrite ED3; exact R5).
        assert (WF5x : vm_wf d3) by (rewrite ED3; exact W5).
        (* ==== the invariant at inflateInit2_'s call ==== *)
        assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt LIB hp AI glob_shzA).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk.
          all: first [ exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                     | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG ]. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
        (* the blocks before the grant: apart from the new block and from V's frame, inside the heap's bounds *)
        assert (OB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b)
                  /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
        { intros b Hb.
          pose proof (blk_apart_in2W _ _ _ _ (ac_lb F) (LA ++ LBL) (ac_fk F) b (p, A, 16 + 112) HP3 Hb) as D1.
          destruct VFK as (cf & INF & VSZ).
          assert (INb : In (to_ablock b) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
          { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
              [left; exact Hb| right; right; exact Hb]. }
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb) as (B0 & _ & BB).
          destruct b as [[pb0 Ab0] kb0].
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INF'
                      ltac:(discriminate)) as [DJ|DJ];
            cbn in DJ, B0, BB; unfold ab3_addr, ab3_size in D1 |- *; cbn [fst snd] in D1 |- *;
            unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0 |- *;
            clear - D1 DJ B0 BB VSZ; repeat split; lia. }
        (* the hooks' and the choices' stores, m3 -> m5 *)
        assert (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
            unfold sub_fp; cbn [outside]; intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
        assert (OUT35 : forall a, 0 <= a < 2^64 ->
                  (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                   \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
                  outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] a).
        { assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
          { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
          intros a Ha HA.
          destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
          - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 O4 Hr ALO ALS SPLO. repeat split; lia.
          - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 O4 Hr ALO ALS SPLO. repeat split; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. unfold q. clear - Hd BK VIM LOA. repeat split; lia.
          - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
            { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
                [pose proof (OB b (OBL b (or_introl Hb))) as (_ & _ & O3 & O4)
                | pose proof (OB b (OBL b (or_intror Hb))) as (_ & _ & O3 & O4)]; clear - O3 O4 Hr; lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
            cbn [outside]. unfold SHB in SB, QBAND. clear - SB QBAND VBAND LOA. repeat split; lia. }
        (* the library before the grant, at its header map, carried to m5 *)
        pose proof LR3 as (HAo & LXo3).
        pose proof LXo3 as (_ & _ & LBRo & _ & _ & HL4 & _).
        assert (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
          by (eapply libx_munchW; [exact LXo3| exact MU35| exact WM35| exact OUT35]).
        (* the library at the grown list at m3 *)
        assert (LR4 : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { exists HAo. pose proof REPL as (_ & _ & _ & _ & _ & _ & TRA & _).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m3 d1 d2);
            [| reflexivity| reflexivity| reflexivity].
          eapply libx_munchW; [exact LXo3| exact MU4| exact WM4|].
          intros a Ha HA. pose proof (OUT35 a Ha HA) as (O1 & _ & _). split; [exact O1| exact I]. }
        assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
          constructor; [| constructor]. cbn [fst snd]. right; left.
          exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
          split; [exact INQ| cbn; unfold q; lia]. }
        (* m3: the hooks' stores lie in the new stream's payload (A_pendGA.minvc_close_callA_fpk) *)
        assert (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { eapply (MCC LIB F RNG2 RNG2 d2 d2 s2 s2 m3 m3 c2 ((p, A, 16 + 112) :: LA) LBL [] errv (sp + -64)
                    (fun a => q + 64 <= a < q + 88)).
          - exact AOK.
          - exact MO3.
          - clear - SPLO ALS. lia.
          - clear - FSZ. lia.
          - fprf.
          - intros a Ha _ NX. split; [apply MU4; rewrite wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]| apply WM4].
          - intros a Xa. left. exists (p, A, 16 + 112). split.
            + unfold lib_arenaA. cbn [length]. replace (S (length LA) - 3)%nat with (S (length LA - 3)) by (clear - HL4; lia).
              cbn [firstn]. left. reflexivity.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. unfold q in Xa. clear - Xa. lia.
          - exact HP4.
          - reflexivity.
          - eapply aef_cells_munchW; [exact AEF3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst]. unfold q.
            clear - BK. lia.
          - exact MI4.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP3| exact HP4| exact RT3].
          - eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4|]. cbn [disjoint_from]. unfold q.
            split; [clear - BK ALO AL; lia| exact I].
          - exact REL3.
          - exact WF3.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact LR4. }
        (* m5: the choices' store is V's pc word (minvo_closeW) *)
        assert (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d3 s2 m5 c3 ((p, A, 16 + 112) :: LA) LBL errv).
        { pose proof MO4 as (_ & _ & _ & _ & SCR4 & _ & _ & _ & SO4 & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ04 & _).
          eapply (minvo_closeW F RNG2 d2 d3 s2 m3 m5 [(V_A F + 16, V_A F + 24); (sp + -64 - 16, sp + -64)] [] c2 c3);
            [exact MO4| exact AOK| exact MU5| exact WM5| | intros iv []| exact MI5| | | | | exact V5| exact REL5| exact WF5x
            | reflexivity| reflexivity| exact KA32| exact KH32| exact KT32| exact KB32| exact KP32| exact KC32| exact KS32
            | exact KN32].
          - constructor; [| constructor; [| apply warmA_nil]].
            + right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
            + (* dsl_u8's 16-byte frame, in the arm's stack *) left. cbn [fst snd]. clear - FSZ SPLO ALS ALO AL. lia.
          - (* the free stack: above want_inf's frame it rides through (the windows end at sp - 64); below it the
               choice lemma hands it on *)
            destruct (stk_split psegs m3 (ac_lo F) (sp + -64) (ac_sp F) STK4 ltac:(clear - FSZ SPLO ALS; lia)) as [_ STU4].
            eapply (stk_merge psegs m5 (ac_lo F) (sp + -64) (ac_sp F)); [exact ST5k| | clear - FSZ SPLO ALS; lia].
            eapply stk_transport_disjoint; [exact STU4| exact MU5| exact WM5|]. cbn [disjoint_from].
            split; [clear - VT ALO ALS SPLO; lia| split; [lia| exact I]].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO4| exact MU5| exact WM5| |];
              cbn [disjoint_from]; repeat split; clear - VIM LOA; lia.
          - unfold stk_shz0, shz0 in SZ04 |- *. unfold ARM_STACK_A in SZ04 |- *.
            eapply (KW3 m3 m5); [exact SZ04| exact MU5| clear - ALS ALO AL; lia| | unfold SHB; clear - VBAND; lia
                                | unfold SHB; clear - LOA; lia].
            rewrite repeat_length. apply shadow_end_bandW; clear - ALS ALO AL AAB AB47; lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR4| exact KT32| exact MU5| exact WM5| | | | | ];
              try (cbn [disjoint_from]; split; [clear - VIM; lia| split; [clear - VIM LOA; lia| exact I]]).
            intros b [<-|Hb]; cbn [disjoint_from]; (split; [| split; [| exact I]]).
            + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - VQ. lia.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - BTOP ALO AL ALS SPLO FSZ. lia.
            + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & O2 & _). clear - O2. lia.
            + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & _ & _ & O4).
              clear - O4 ALO ALS SPLO. lia. }
        (* the same invariant at the library's header map before the grant (A_pendCloseA's input) *)
        pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
        assert (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d3 (pws c3) ((p, A, 16 + 112) :: LA) LBL HAo).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m5 d1 d3);
            [exact LXo5| rewrite KH32; reflexivity| rewrite KT32; reflexivity| rewrite KB32; reflexivity]. }
        assert (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d3 s2 m5 c3
                         ((p, A, 16 + 112) :: LA) LBL errv) by (eapply minvo_swapW; [exact MO5| exact LX5]).
        pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _ & AEF5 & SO5 & _ & _ & _ & _ & _ & _ & _ & _ & STK5 & _ & RTC5 & SZ05
                           & _ & _ & GLOB5 & _).
        pose proof (VERS m5 MI5 GLOB5) as (VB5 & VS5).
        (* the window bits *)
        assert (CHO8 : (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d2) < 8)%N)
          by (apply choiceDA_ltW; lia).
        assert (CHO5 : (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5
                               (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d2))) < 5)%N)
          by (apply choiceDA_ltW; lia).
        set (wb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2))) in *.
        assert (WBOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_ok wb)
          by (rewrite <- EWB; apply iwb_okW; clear - CHO8 CHO5; lia).
        assert (WBR : -15 <= wb <= 47) by (rewrite <- EWB; apply iwb_rangeW; clear - CHO8 CHO5; lia).
        (* the stream's facts at m5 *)
        assert (NQ : nshz q 112 = 14%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold q; clear - BK; lia). change (2 ^ 3) with 8.
          replace ((q + 112 - 1) / 8 - q / 8 + 1) with 14 by (unfold q; clear - B16; Z.div_mod_to_equations; lia).
          reflexivity. }
        assert (SZQ5 : shz0 psegs m5 q 112).
        { unfold shz0 in SZQ |- *.
          assert (SE : shadow_of q + Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz q 112))) <= SHB + 2 ^ 44).
          { rewrite repeat_length. apply shadow_end_bandW; unfold q; clear - BK AL AH; lia. }
          eapply (KW3 m3 m5); [| exact MU5| unfold q; clear - BK; lia| exact SE| unfold SHB; clear - VBAND; lia
                              | unfold SHB; clear - LOA; lia].
          eapply u8ro_shadow_keepW2; [exact SZQ| exact MU4| unfold q; clear - BK; lia| exact SE| exact QBAND]. }
        assert (USP : bv_unsigned (wz (sp + -64)) = sp + -64)
          by (apply unsigned_lit; clear - SPLO ALS ALO AL FSZ AAB AB47; lia).
        (* ==== inflateInit2_(q, wb, "1.3.1", 112) (A_i2wStmt.inflateInit2_stmtA) ==== *)
        cbv zeta. rewrite EWB.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (true, d2)))))) with d3.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { (* LibRepA revision 8 (zlib 1.4): the call's LEAF is kept (A_zleafA), for the new stream's CARq / CARw *)
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.implMDA_leaves.
          eapply (I2W (ac_L F) RNG2 d3 s2 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) HAo m5)
            with (lo := ac_lo F) (pv := q) (wb := wb).
          - rewrite <- app_assoc. exact HP5.
          - exact RSV.
          - exact HOOK_CI.
          - rewrite KB32. exact LBRo.
          - exact AEF5.
          - exact (vw_sched32 _ WF5x).
          - pose proof (vw_alloc_n _ WF5x) as AN. clear - AN. lia.
          - rewrite KN3. destruct ROOM as (_ & RM & _). unfold ARM_TICKS_MAX in RM. clear - RM. lia.
          - exact (vw_cfg _ WF5x).
          - rewrite KB3, KN3. exact (di_ids _ DI).
          - exact MI5.
          - exact RTC5.
          - rewrite USP. destruct (stk_split psegs m5 (ac_lo F) (sp + -64) (ac_sp F) STK5 ltac:(clear - SPLO ALS FSZ; lia))
              as [S _]. exact S.
          - exact ALO.
          - unfold HIGHMEM_LO. clear - ALO AL. lia.
          - rewrite USP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.I2W_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
            clear - SPLO ALS. lia.
          - rewrite USP. clear - FSZ TOP. lia.
          - rewrite USP. clear - SP16. Z.div_mod_to_equations. lia.
          - rewrite USP. unfold stk_shz0 in SZ05 |- *. unfold ARM_STACK_A in SZ05.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072);
              [clear - ALS ALO AL; lia| clear - SPLO; lia| lia| clear - FSZ; lia| clear - AAB AB47; lia| exact SZ05].
          - reflexivity.
          - vm_compute. reflexivity.
          - exact FRM0.
          - exact HTR.
          - exact UZ1.
          - intros NI. exfalso. exact (NI WBOK).
          - exact VB5.
          - exact VS5.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA.
            eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize Nat.add].
            split; [unfold q; clear - VQ; lia| split; [unfold q; clear - BTOP ALO AL ALS SPLO FSZ; lia| exact I]].
          - unfold q. clear - B16. Z.div_mod_to_equations. lia.
          - unfold q. clear - BK. lia.
          - exact SZQ5.
          - unfold amem_rng, SHB, HIGHMEM_LO, q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A.
            clear - BK AH. lia.
          - unfold q. clear - BK. lia.
          - left. unfold q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A. clear - BK ALO AL. lia.
          - exists (p, A, 16 + 112). split.
            + apply in_or_app. left. apply in_or_app. right. left. reflexivity.
            + unfold ab3_addr, ab3_size, q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A. cbn [fst snd]. lia.
          - rngkx FPLE2 FSTK.
          - rngkx FPLE2 FSTKS.
          - rngkx FPLE2 FIMG.
          - rngkx FPLE2 FIMGS.
          - exact RQ.
          - change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A with 112. rewrite NQ. exact RQS.
          - clear - WBR. lia. }
        (* ==== after inflateInit2_ ==== *)
        exact (wi_createT F RNG d d1 EG s m c LA LBL errv hn x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2
           IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR PLP ROOM RSV S1SP SZW SWW RA2 FRM0 sp
           FSZ HNSu MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV
           FVS FFR FFRS SP16 SPLO STL FSTKk ZH LO64 LOAT SPH64 REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg
           KTe KLv HG VT WFC PRE PB SHB0 SZV0 SZP0 RVA RPA VIMA PLP' m1 MU1 WM1 MI1 ST1 FR1 SHB1 DJF V1 WFc ALv VPv
           VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12
           y13 y14 y15 y16 y17 m2 MU2 WM2 MI2 V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND
           SZ0K LAD FR2 FRW2 STA2 WA SI MO2 s2 RNG2 FPLE2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 p A BR
           LIVE V3 REL3 WF3 CH3 SCR3 HP3 LR3 BLK3 RA3 RSA3 MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3
           SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRW3 ST3 PR03 WR03 B1 R4 W4 K4 B2 R5 W5 K5 BK BN0 BTOP B16 INQ SHQ
           RQ SZQ RQS MU4 WM4 MI4 BLK4 LR3g MO3 PLP2 WFC3 PRE3 PB3 SHB3 SZV3' SZP3 RVA3 RPA3 VIMA3 PLP3 BUFAP VQ QBAND
           V4 PB4 SZV4 PR3 SZP4 QR PLQ L80 VSPD PBQ m5 z14 z15 MU5 WM5 MI5 V5 PB5k ST5k SHB5k SZV5k SZP5k KW3 EWB KB3
           KN3 KS3 KC3 KP3 KH3 KT3 KA3 KB32 KN32 KS32 KC32 KP32 KH32 KT32 KA32 ED3 REL5 WF5x MCC OB MU35 WM35 OUT35
           HAo LXo3 LBRo HL4 LXo5 LR4 HP4 MO4 MO5 SDF SIF SDM SIM TRF TFP TRA TRC TRB TRT LX5 MO5h HP5 AEF5 SO5 STK5
           RTC5 SZ05 GLOB5 VB5 VS5 CHO8 CHO5 WBOK WBR NQ SZQ5 USP).
      + (* ======== refused: return 0 (A_wantinfWA.wi_nullA) ======== *)
        destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
        cbv beta iota delta [negb].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_nullA.
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST3 | exact FRW3 | exact MI3
                             | (rngkx FPLE2 FSTKk)
                             | idtac ]
             end.
        all: try (clear - ALS SPLO; lia).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta. cbn [snd].
        split; [exact FPLE2|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA3.
        exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m3, (set_pc c (u8_pc c)), 0.
        split; [subst sp; reflexivity|]. split; [exact FRM0|].
        split.
        { exists LA, LBL, errv.
          split; [exact V3|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          rewrite KPg, KCf, EBUF. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI); [exact PR03| intros a Ha; left; exact Ha]|].
        split; [exact DI1|]. split; [exact MF1|]. split; [exact WR03|].
        (* r2: the hn cell, untouched by this path, rides through V's window (A_hnslotA.hn_cell_keepA) *)
        destruct (HNSu tt) as [HN0|(HNE & (hv & HV0) & _ & HNT & HNB)].
        { split; [intros HNZ; exfalso; exact (HNZ HN0)|]. split; [intros HNZ; exfalso; exact (HNZ HN0)| reflexivity]. }
        assert (HNS1 : ac_sp F <= hn)
          by (rewrite HNE, S1SP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia).
        split.
        { intros _. exists hv. split; [|exact I].
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
            [exact AOK| exact PR03| exact HNS1| clear - HNB AB47; lia| exact HV0]. }
        (* r3: hn's shadow byte rides through V's window *)
        split; [intros _; exact (hn_shbyte_presW F m m3 hn AOK PR03 HNS1 ltac:(clear - HNB AB47; lia))| reflexivity].
  Qed.

  (** the site, ed.3's statement (the post with hn's shadow byte kept) *)
  Theorem want_inf_siteA_r2_proof3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Proof. exact (wi_splitW wi_hitW wi_missW). Qed.

  (** the site, ed.2's statement (what done rows cite), by the statement file's stmt3 -> stmt *)
  Theorem want_inf_siteA_r2_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3_to_stmt. exact want_inf_siteA_r2_proof3. Qed.
End WisiteA.
