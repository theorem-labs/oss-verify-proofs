(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DslSpec: shared:KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD | Both:PenvA); body whole paths to twinned texts given `Both.`: AsanW.ABase 6, AsanW.AMalloc_iface 4, D6A.ImplAKit 1, DUA.Sp.A_hsiteA 3, DUA.Sp.A_ksiteA 2, DUA.Sp.A_reportWA 2, DUA.Sp.A_zallocA 1. EDITION r1 (g-residue           ,        's cascade of       ): the site statement's `0 < P` (                      ) is handed to the LAID both A_reportWA.rpA_run, whose Section keeps `0 <= P` and whose lemma asks `0 < P` (its R-1) and frees x29 / x30 at dsl_note's entry (its R-3): proof only. *)
(*         (the ASan report site; r0           ): the proof of A_rsiteS.report_siteA_stmt. dsl_report's walk
   (A_reportWA.rpA_run: the frame, the hash, the tail call) brings the machine to dsl_note's entry at the caller's sp with
   the report's arguments; the invariant rides through dsl_report's 16 bytes below sp (A_minvA.minvc_close_armA);       's
   note site (A_nsiteS.note_siteA_stmt, a Section hypothesis) prints the line; Printf_lines.line_report renders it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
(* RETARGET (         ,     one statement): the 11-15 A_nsiteS / A_rsiteS statements are the placed AU sites *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_reportWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(* ---- the line's length (PA_model's renderer facts, restated) ---- *)
Lemma rpt_udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma rpt_udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (rpt_udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma rpt_sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (rpt_udecZ_length (- v)). pose proof (rpt_udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma rpt_hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.

Lemma rpt_line_length : forall what rc p, zlength what <= 64 -> 1 <= zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength in *. rewrite !length_app. cbn [length s String.length].
  pose proof (rpt_sdecZ_length rc). pose proof (rpt_udecZ_length (Z.of_N (lengthN p))). unfold udecN, hex16.
  rewrite rpt_hex_aux_length. cbn [length]. lia.
Qed.

Lemma rpt_line_bytes : forall what rc p, Forall (fun c => 0 <= c < 256) what ->
  Forall (fun c => 0 <= c < 256) (report_line what rc p).
Proof.
  intros what rc p H. unfold report_line.
  repeat (apply Forall_app; split); first [exact H | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN
    | apply bytes_ok_hex16 | constructor; [lia| constructor]].
Qed.

(** a table row's address lies in the image's read-only strings *)
Lemma rpt_strs_has_range : forall a s0, strs_hasA a s0 = true -> AddrAU.seg0_lo <= a /\ a + zlength s0 + 64 <= (addr! (AddrAU.seg0_hi + 0x1000)).
Proof.
  intros a s0 H. unfold strs_hasA in H. apply existsb_exists in H as ([a' s'] & Hin & He).
  apply andb_prop in He as [E1 E2]. apply Z.eqb_eq in E1. cbn [fst snd] in *. subst a'.
  destruct (list_eq_dec Z.eq_dec s' s0) as [<-|]; [| discriminate].
  pose proof (proj1 (Forall_forall _ _) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.spine_strs_rsegK _ Hin) as X.
  exact X.
Qed.

(** a table row holds bytes (computed over PenvA's table) *)
Lemma rpt_strs_bytes : forall a s0, strs_hasA a s0 = true -> Forall (fun c => 0 <= c < 256) s0.
Proof.
  intros a s0 H. unfold strs_hasA in H. apply existsb_exists in H as ([a' s'] & Hin & He).
  apply andb_prop in He as [_ E2]. cbn [snd] in E2.
  destruct (list_eq_dec Z.eq_dec s' s0) as [<-|]; [| discriminate].
  assert (B : forallb (fun q : Z * list Z => forallb (fun c => (0 <=? c) && (c <? 256)) (snd q)) A_SPINE_STRS = true)
    by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) B _ Hin) as X. cbn [snd] in X.
  apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) X c Hc) as Y.
  apply andb_prop in Y as [Y1 Y2]. apply Z.leb_le in Y1. apply Z.ltb_lt in Y2. lia.
Qed.

Lemma rpt_unsigned_lit8 : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.

(** the model's bytes are the machine's *)
Lemma rpt_bytes_map : forall p, Forall (fun b => 0 <= b < 256) p -> map bv_unsigned (to_bytes p) = p.
Proof.
  intros p FB. unfold to_bytes. rewrite map_map. rewrite <- (map_id p) at 2. apply map_ext_Forall.
  eapply Forall_impl; [| exact FB]. cbn. intros a Ha. apply rpt_unsigned_lit8. exact Ha.
Qed.

Section RsiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** A_minvA's laws (minvc_close_armA's Section hypotheses, word for word) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** the image-law hypotheses as ONE record, sites/au/AsanLawsA_r2 (                    GS_FRAME / ACI_FILE / ACI_BUF are its
      al_gs_frame / al_aci_file / al_aci_buf) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  (** the AU note site (sites/au/note_siteA_r2 = the carried 11-15 A_nsiteS) *)
  Hypothesis NOTE : note_siteA_r2_stmt librep hp AI glob_shzA.

  (** the proof of the AU report site (sites/au/report_siteGP_r2 = the carried 11-15 A_rsiteS) *)
  Theorem report_siteA : report_siteGP_r2_stmt librep hp AI glob_shzA.
  Proof.
    unfold report_siteGP_r2_stmt.
    intros F RNG d s m c what p W P rv sp rcw x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 FR fc AOK FP MI SF0 SF3 SPL SPH SP16 WS WL RV RCW FB PB SZ P0 PE PAP RP RS OB FRM0.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, NOTE_STACK_A in *.
    destruct MI as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + 648 <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (LEN : Z.of_nat (length (to_bytes p)) = zlength p) by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
    (* the model: zreport = znote of the report's line *)
    change (zreport psa_so set_so_psa what rv p d) with (znote psa_so set_so_psa (report_line what rv p) d).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ==== dsl_report's walk, to dsl_note's entry ==== *)
    rewrite <- LEN.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_reportWA.rpA_run FR fc P (to_bytes p)) with (lo := ac_lo F).
    - apply Z.lt_le_incl. exact P0.
    - rewrite LEN. exact PE.
    - exact STL.
    - lia.
    - unfold HIGHMEM_LO. lia.
    - lia.
    - exact MEMI.
    - exact (proj1 RTC).
    - exact PB.
    - rewrite LEN. exact SZ.
    - exact P0.
    - rewrite LEN. exact PAP.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
    - exact FIMG.
    - rewrite LEN. exact RP.
    - rewrite LEN. exact RS.
    - intros m' y5 y6 y7 y16 y17 y28 y29 y30 MU WM MI' ST'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== the invariant at dsl_note's call: dsl_report wrote only its 16 bytes below sp ==== *)
      assert (DJS : forall A0 n0, A0 + n0 <= sp - 16 \/ sp <= A0 -> disjoint_from [(sp - 16, sp)] A0 n0)
        by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
      assert (WA : warmA F [(sp - 16, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (STA' : stk psegs m' (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST'| eapply stk_transport_disjoint; [exact STH| exact MU| exact WM| apply DJS; lia]| lia]. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
        apply DJS. left. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      assert (V' : VAT psegs m' (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJS.
        unfold VSIZE. lia. }
      assert (MC : MemInvAc librep hp AI glob_shzA F RNG d s m' c).
      { eapply (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF);
          [exact MO| exact AOK| exact MU| exact WM| exact WA| exact SI| exact MI'| exact STA'| | reflexivity| exact SZ0'
          | | exact V'| exact REL| exact WF| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
            apply DJS; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU| exact WM| | | | |]; try (apply DJS; lia).
          intros b Hb. apply DJS. left.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb). lia. }
      (* ==== dsl_note(V, the format, what, rc, n, h) (      's note site) ==== *)
      rewrite (rpt_bytes_map p FB).
      assert (LNp : Z.of_N (lengthN p) = Z.of_nat (length (to_bytes p)))
        by (rewrite lengthN_length; unfold to_bytes; rewrite length_map; apply nat_N_Z).
      pose proof (fnv_fold_range p fnv_basis ltac:(unfold fnv_basis; lia)) as RH. fold (fnv64 p) in RH.
      pose proof (rpt_strs_has_range W what WS) as WR.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG d s m' c Printf_fmts.FMT_report (report_line what rv p)
                 [PL.PA_s what; PL.PA_i rv; PL.PA_lu (Z.of_N (lengthN p)); PL.PA_lu (fnv64 p)]
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_reportWA.A_RP_FMT sp []).
        - exact AOK.
        - exact FP.
        - exact MC.
        - exact SF0.
        - exact SF3.
        - unfold ARM_STACK_A, NOTE_STACK_A. lia.
        - replace (8 * zlength (@nil word)) with 0 by reflexivity. lia.
        - exact SP16.
        - cbn [u64s]. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
        - vm_compute. reflexivity.
        - cbn [args_staticA app arg_staticA].
          rewrite !unsigned_lit by (rewrite <- ?LNp; unfold zlength in *; lia).
          split; [exact WS|]. split; [split; [exact RV| exact RCW]|].
          split; [split; [lia| exact (eq_sym LNp)]|]. split; [split; [exact RH| reflexivity]| exact I].
        - exact (Printf_lines.line_report what rv (lengthN p) (fnv64 p) WL RV ltac:(rewrite LNp; unfold zlength in *; lia) RH).
        - reflexivity.
        - apply rpt_line_length. exact WL.
        - apply rpt_line_bytes. exact (rpt_strs_bytes W what WS).
        - exact OB.
        - exact FRM0. }
      intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
      unfold note_postA in POST |- *.
      destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                        & ESND & MC'' & PR & MU2 & WM2 & KEEP).
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MC''|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR].
               eapply (presF_armA AI);
                 first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU | exact WM | exact WA | exact SI ]. }
      split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
               unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
      split. { eapply wmono_trans; [exact WM| exact WM2]. }
      intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End RsiteA.
