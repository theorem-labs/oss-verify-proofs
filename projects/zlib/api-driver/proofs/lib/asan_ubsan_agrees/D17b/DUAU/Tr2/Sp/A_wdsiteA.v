(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(*        (                ), seat of             ,             the NON-WALK part of the both twin of                    under the split by name (       's order of       ; b6's cut                              and its split tool b6_splitemit          on my staged twin): every utility lemma, with the template's names and statements (six arm composers cite                   ); the site theorem want_def_siteA is in A_wdsiteAW.v. This part takes no machine step and cites no walk: A_wdsegA and A_wdwalkA, which it Requires for wbA and the five choices' definitions, are those texts' non-walk parts. The comment below is the template's and describes the whole text. *)
(* reloc14 678e8c1ab93f95caa65678b0aee20e94 *)
(*         (           the want_def site, WD_TAIL;           ): the proof of A_wdsiteS.want_def_siteA_stmt (r2) at
   the library representation LibRepA.librepA, the instance the arms run at. It replays pc-inflate's A_wisiteA
   (want_inf's, its twin) line for line where the two functions agree. want_def's walk is A_wdsegA, packaged at the
   stack level in A_wdwalkA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - deflateInit2_: A_d2wStmt.deflateInit2_stmtA r1 (Section hypothesis D2W, the form (i) whole call), the invariant
     re-closed at the call by        's A_pendGA.minvc_close_callA_fpk and after it by A_pendCloseA (plain_closeA on a
     failed create, pend_closeA on a good one);
   - dsl_note: A_nsiteS.note_siteA_stmt (NOTE_L,       's) at librepA on a failed create, and the OPENED
     A_nsiteSo.note_siteAo_stmt (NOTE_PO) at A_hputLS.librepPendA on a good one, so that dsl_hput runs at the arena list
     the callers' writability is stated over;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (HPUTL, pc-inflate's), the pending representation
     introduced by A_hputLS.PEND_INTRO_A; then the store of n to *hn (wd_put0A / wd_putNA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.   (*            was Sp.A_nsiteS (the placed AU note site, renames only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdsegA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdwalkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputLS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_note.   (* DU NAMES: sdecZ_length, image-free (11-15 U_fr_note's) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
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

(** an order fact between literals, without lia's scan of a large context *)
Ltac zcst := first [ apply Z.leb_le; reflexivity | apply Z.ltb_lt; reflexivity | split; zcst ].

(** a shadow fact of application memory rides through a write to the stack (above the shadow band) *)
Lemma wd_u8ro_shadow_keep : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P < 2 ^ 47 -> Z.of_nat (length bs) <= 2 ^ 45 ->
  0x7fff7f800000 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  left. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** one dsl_u8 read moves only the program counter: mfA 1 *)
Lemma wd_mfA_u8 : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a range ending on a granule boundary that the runtime accepts has a zero shadow *)
Lemma wd_shz_al_shz0 : forall m P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len -> shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

(** the number of shadow bytes of a range in application memory is small *)
Lemma wd_nshz_small : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> Z.of_nat (nshz P len) <= 2 ^ 45.
Proof.
  intros P len H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** a shadow fact rides through a write outside the shadow band (below it, or above its end) *)
Lemma wd_u8ro_shadow_keep2 : forall m m' lo hi P (bs : list byte),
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
Lemma wd_shadow_end_band : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= SHB + 2 ^ 44.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the create path's D-state bookkeeping after the call (pc-inflate's A_wisiteA helpers, renamed): the grant, the
    call's ticks, a tick and a print joined, dsl_hput's step *)
Lemma wd_mfA_zgrant : forall (d : DS) p t, d_pc d <= d_fe d ->
  mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma wd_mfA_alloc : forall j (d : DS) bl k, 0 <= j -> d_pc d <= d_fe d -> d_alloc_n d <= k <= d_alloc_n d + j ->
  mfA j d (sd_alloc_n (sd_blocks d bl) k).
Proof. intros j d bl k J H Hk. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma wd_mfA_transW : forall k1 k2 (d d' d'' : DS), mfA k1 d d' -> mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 ->
  mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' MA MB H1 H2.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_join : forall k (d d' d'' : DS), mfA k d d' -> mfA k d' d'' -> d_alloc_n d'' = d_alloc_n d' ->
  d_out_bytes d' = d_out_bytes d -> mfA k d d''.
Proof.
  intros k d d' d'' MA MB EA EO.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_of_mf : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Lemma wd_vm_wf_alloc : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

Lemma wd_dinv_alloc : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
Proof.
  intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply wd_vm_wf_alloc; assumption.
Qed.

Lemma wd_NoDup_app_disj : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
  inversion N1 as [|? ? NI N1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the grants' ids join the table's: fresh, distinct, below the new tick count *)
Lemma wd_ids_ok_grow : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
  (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
Proof.
  intros nb bl n k [FB DB] NBI NBD Hk. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
  - rewrite map_app. apply wd_NoDup_app_disj; [exact NBD| exact DB|].
    intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
    rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
Qed.

Lemma wd_mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl_hput's D-state step: its slot read, the victim's destructor (blocks only) and the new table *)
Lemma wd_mfA_hput : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mfA 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  assert (M : mfA 0 dA (snd (u8DA dA))).
  { unfold u8DA. destruct (Z.leb_spec (d_fe dA) (d_pc dA)); cbn; constructor; cbn; try reflexivity; try lia;
      exists []; reflexivity. }
  replace 0 with (0 + 0) by reflexivity. eapply wd_mfA_transW; [exact M| | lia| lia].
  destruct M. rewrite E. unfold hclr. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a store window above [B] misses every range below it *)
Lemma wd_disjoint_from_above : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(**          's cells ride through stores above the image *)
Lemma wd_aef_cells_munch : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)].
  (*      (         ): the 4096-byte extent cell's size by change, never by cbn (a unary 4096: 3.1 s u) *)
  match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
Qed.

(** want_def's note line (DU/Sp/A_wdtail.wd_line), its length and its bytes *)
Definition wd_lineW (lv wb ml st rc : Z) : list Z :=
  DslBytes.s "want_def lvl=" ++ DslBytes.sdecZ lv ++ DslBytes.s " wb=" ++ DslBytes.sdecZ wb
  ++ DslBytes.s " ml=" ++ DslBytes.sdecZ ml ++ DslBytes.s " st=" ++ DslBytes.sdecZ st
  ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ nl.
Lemma wd_line_lenW : forall lv wb ml st rc, 1 <= zlength (wd_lineW lv wb ml st rc) <= 239.
Proof.
  intros a b c e f. unfold wd_lineW, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length a) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length b) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length c) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length e) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length f) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (DslBytes.sdecZ a). generalize dependent (DslBytes.sdecZ b).
  generalize dependent (DslBytes.sdecZ c). generalize dependent (DslBytes.sdecZ e).
  generalize dependent (DslBytes.sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wd_line_bytesW : forall lv wb ml st rc, Forall (fun ch => 0 <= ch < 256) (wd_lineW lv wb ml st rc).
Proof.
  intros a b c e f. unfold wd_lineW, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section WdsiteA.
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
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs (pc-inflate's A_wisiteA REPL) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the calls' contracts *)
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  (** the library's deflate streams are ZdRepA's (A_d2wStmt's post names it; the arms' instance sets srep_defA to it,
      so an arm discharges this by the identity) *)
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  (** the note before dsl_hput: OPENED (      's A_nsiteSo, FIT       ), so dsl_hput runs at the arena list the
      callers' writability is stated over *)
  Hypothesis NOTE_PO : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise; pc-inflate's A_wisiteA HOOK_CI) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" deflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA; pc-inflate's A_wisiteA VERS) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept (as A_ksiteA.minvo_frameK), for a step that
      also moved V's cells and the D-state's read fields *)
  Lemma minvo_closeWD : forall F RNG (d d' : DS) s m m' W S (c c' : vmc) LA LBL errv,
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

  (** the opened invariant at another representation of the library, the rest kept *)
  Lemma wd_minvo_swap : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> L2 m d (pws c) LA LBL ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros L1 L2 F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) L2'.
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj L2' REST))))))).
  Qed.

  (** a block of the list around a new block is apart from it *)
  Lemma wd_blk_apart_in2 : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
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
  Lemma wd_libx_munch : forall W m m' (d : DS) ps LA LBL HA,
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

  (** a block of the callers' list is apart from a block placed after it in the heap's list (NoDup) *)
  Lemma wd_blk_apart_new : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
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

  (** a munch above the image is apart from every range inside it *)
  Lemma wd_dj_img : forall (W : list (Z * Z)) A n, Forall (fun iv => AddrAU.img_hi <= fst iv) W -> A + n <= AddrAU.img_hi ->
    disjoint_from W A n.
  Proof.
    induction W as [|[l h] W IH]; intros A n FW H; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [left; lia| apply IH; assumption].
  Qed.

  (** the runtime's image cells ride through writes above the image *)
  Lemma wd_rt_cells_keep : forall m m' W, munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrAU.img_hi <= fst iv) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros m m' W MU WM FW.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
    all: first [ eapply rw_cells_transport; [eassumption| exact MU| exact WM| apply wd_dj_img; [exact FW| cbn; lia]]
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.cell_munchA;
                   [exact MU| apply wd_dj_img; [exact FW| cbn; lia]| lia| cbn; lia| eassumption] ].
  Qed.

  (**          's statics ride through writes above the image *)
  Lemma wd_aef_keep : forall m m' W (dd : DS), munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrAU.img_hi <= fst iv) W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m dd -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' dd.
  Proof.
    intros m m' W dd MU WM FW (A1 & A2 & A3 & (rest & LR0 & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply wd_dj_img; [exact FW| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply wd_dj_img; [exact FW| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply wd_dj_img; [exact FW| cbn; lia]].
    - exists rest. split; [exact LR0|].
      eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply wd_dj_img; [exact FW|]].
      (*      (         ): the 4096-byte extent cell's size by change, never by cbn (2.4 s u) *)
      match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
  Qed.

  (** the globals' shadow rides through writes outside the shadow of the image *)
  Lemma wd_glob_keep : forall m m' W, munch W m m' -> wmono psegs m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> glob_shzA m -> glob_shzA m'.
  Proof.
    intros m m' W MU WM FW G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
    assert (Ha : 0 <= a < AddrAU.img_hi) by lia.
    assert (SB : SHB <= shadow_of a < SHB + 2 ^ 44).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split; [| intros X; apply WM; exact X]. apply MU.
    rewrite Mem.wa_unsigned by (unfold SHB in SB; lia).
    clear - FW SB. induction W as [|[l h] W IH]; cbn [outside]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** an application range's zero shadow rides through writes outside the shadow band *)
  Lemma wd_shz0_keep : forall m m' W P n, munch W m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
    shz0 psegs m P n -> shz0 psegs m' P n.
  Proof.
    intros m m' W P n MU FW H0 H1 H2 S. unfold shz0 in *. eapply u8ro_transport; [exact S| exact MU|].
    rewrite repeat_length.
    assert (SL : SHB <= shadow_of P)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (wd_shadow_end_band P n H0 H1 H2) as SE.
    clear - FW SL SE. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** mfA is monotone in its bound *)
  Lemma wd_mfA_mono : forall k k' (d d' : DS), mfA k d d' -> 0 <= k <= k' -> mfA k' d d'.
  Proof. intros k k' d d' [] K. constructor; first [assumption | lia]. Qed.

  (** mfA composes, the bounds adding *)
  Lemma wd_mfA_trans : forall k1 k2 (d1 d2 d3 : DS), mfA k1 d1 d2 -> mfA k2 d2 d3 -> mfA (k1 + k2) d1 d3.
  Proof.
    intros k1 k2 d1 d2 d3
      [p1 c1 o1 f1 r1 t1 sm1 bu1 st1 ok1 le1 sk1 sw1 lr1 ch1 nf1 fl1 ab1 sc1 an1 pc1 ob1 ow1 (n1 & E1) (a1 & G1) ac1]
      [p2 c2 o2 f2 r2 t2 sm2 bu2 st2 ok2 le2 sk2 sw2 lr2 ch2 nf2 fl2 ab2 sc2 an2 pc2 ob2 ow2 (n2 & E2) (a2 & G2) ac2].
    constructor; try congruence; try lia.
    - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
    - exists (a2 ++ a1). rewrite G2, G1, app_assoc. reflexivity.
  Qed.

  (** one dsl_u8 read moves only the program counter: mfA 0 *)
  Lemma wd_mfA_u8_0 : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (u8DA d)).
  Proof.
    intros d H. unfold u8DA.
    destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** the five choices of the create path against the walk's values (U's A_wantdef.choices5_sim) *)
  Lemma wd_choices5A : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> dinv d ->
    vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) (A_wdwalkA.wdA_v5 c)
    /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ mfA 0 d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ -1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)) = A_wdwalkA.wdA_lv c (to_bytes (d_prog d))
    /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))) =? 8)
                            && negb (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d))))) =? 0)%N)%bool
                       then 9 else 8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))
                      (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))) = A_wdwalkA.wdA_wb c (to_bytes (d_prog d))
    /\ 1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))) = A_wdwalkA.wdA_ml c (to_bytes (d_prog d))
    /\ Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) = A_wdwalkA.wdA_st c (to_bytes (d_prog d)).
  Proof.
    intros PAY CFG d c REL WF DI.
    set (P := to_bytes (d_prog d)).
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> dinv dd -> d_prog dd = d_prog d ->
              (n =? 0)%N = false ->
              fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd) = (Z.to_N (u8_val cc P) mod n)%N
              /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd)) (A_wdwalkA.vnx cc) /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ mfA 0 dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n dd)) = d_prog d).
    { intros n dd cc R W D EP Hn. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.u8_simA hp PAY CFG dd cc R W) as (A & R1 & W1 & K1).
      pose proof (vw_cur _ W) as (_ & PCFE & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA dd D) as D1. pose proof (wd_mfA_u8_0 dd PCFE) as M1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact D1|]. split; [exact M1|].
      split; [exact K1|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 11%N d c REL WF DI eq_refl eq_refl) as (F1 & R1 & W1 & D1 & M1 & K1 & E1).
    destruct (STEP 8%N _ _ R1 W1 D1 E1 eq_refl) as (F2 & R2 & W2 & D2 & M2 & K2 & E2).
    destruct (STEP 3%N _ _ R2 W2 D2 E2 eq_refl) as (F3 & R3 & W3 & D3 & M3 & K3 & E3).
    destruct (STEP 9%N _ _ R3 W3 D3 E3 eq_refl) as (F4 & R4 & W4 & D4 & M4 & K4 & E4).
    destruct (STEP 5%N _ _ R4 W4 D4 E4 eq_refl) as (F5 & R5 & W5 & D5 & M5 & K5 & E5).
    rewrite F1, F2, F3, F4, F5.
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (A_wdwalkA.vnx c) P) as B2.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) as B3.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) as B4.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) as B5.
    split; [exact R5|]. split; [exact W5|]. split; [exact D5|].
    split. { replace 0 with (0 + 0 + 0 + 0 + 0) by reflexivity.
             eapply wd_mfA_trans; [| exact M5]. eapply wd_mfA_trans; [| exact M4].
             eapply wd_mfA_trans; [| exact M3]. eapply wd_mfA_trans; [exact M1| exact M2]. }
    split. { destruct K1 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
             destruct K2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
             destruct K3 as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15).
             destruct K4 as (J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9 & J10 & J11 & J12 & J13 & J14 & J15).
             destruct K5 as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15).
             repeat split; congruence. }
    unfold A_wdwalkA.wdA_lv, A_wdwalkA.wdA_wb, A_wdwalkA.wdA_ml, A_wdwalkA.wdA_st, A_wdsegA.wbA.
    fold P.
    set (b1 := u8_val c P) in *. set (b2 := u8_val (A_wdwalkA.vnx c) P) in *.
    set (b3 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) in *.
    set (b4 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) in *.
    set (b5 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) in *.
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N Pos.of_succ_nat].
    pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3'.
    split; [lia|].
    split.
    { unfold ZArmsGen.wb_of.
      replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      assert (WR3 : b3 mod 3 = 0 \/ b3 mod 3 = 1 \/ b3 mod 3 = 2) by lia.
      destruct WR3 as [W|[W|W]]; rewrite W; reflexivity. }
    split; lia.
  Qed.

  (** a zero shadow over one byte is its shadow byte *)
  Lemma wd_shz0_1 : forall m x, shz0 psegs m x 1 -> u8ro psegs m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
  Proof.
    intros m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
    rewrite Z.sub_diag in S. exact S.
  Qed.
End WdsiteA.
