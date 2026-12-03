(** * ZL2W.RtIendJd — inflateEnd on the ASan round-trip image at J, at zlib's DEFAULT allocator (zcfree), against the
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      model act [iend_actD pw ps] = rzc_specA uncompress2's frees (            ,           ;                          
      s2,        's shape 3 of note-0021).  NEW.
    inflateEnd (       ) calls the stream's zfree = zcfree, which tail-calls free: for the window first (if any;
    ra IEND_RA1 =        ), then for the state (ra IEND_RA2 =        ).  Both ras are in ALLOC_RAS, and inflateEnd
    sets s0 = S + 56 before both calls; the stream is in a frame below lo <= sp, so the frame-pointer chain stops at
    once (unwind_ok), and each free is             's free core at J [free_coreJ] as is.
    The proof is c14's W5A/A/Zc_iendA.inflateEnd_proofX at J: its segments by       's JM_evt, each free by JM_bind
    on [FREEC] (the model's a_free_k), the last free closed by the right identity [JM_ret_r] (the act ends in the
    state's free, with no return after it, as rzc_specA's text).
    The pre is inflateEnd_cpsX's (W5A/A/Zc_iendA) without the CPS class, plus the model's blocks [ps] / [pw] at the
    stream's addresses; the post is inflateEnd_cpsX's at J (with rt_vsh kept and the stdout state).
    ASan 1.4 (            ,           ;           s1): the two Requires of W5A/A/Z_iinitA / Z_iinitA2 are dropped.
    No name of either is cited here, and both are (B) at 1.4 (inflateInit_ is `j inflateInit2_`).  The Require of
    ZL2W/RtDinitJ is dropped too: no RtDinitJ name is cited here, and RtDinitJ's 1.4 build waits on the deflate side
    (Zr_dinitAR_w1..w6), so it would hold this text back. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_iinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ireset2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import RefInflateSafeS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iendA.
Section IENDJD.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREEC : free_coreJ step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

(** right identity at J: an act followed by its own return is the act (itree is inductive: bind t Ret = t) *)
Lemma bind_ret_r_eq : forall {X} (t : ITree.itree node X), ITree.bind node t (fun r => ITree.Ret r) = t.
Proof.
  intros X t. induction t as [r|n k IH|k IH]; cbn [ITree.bind]; [reflexivity| |];
    f_equal; apply functional_extensionality; intros x; apply IH.
Qed.

Lemma JM_ret_r : forall {A} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState A) s Q Σ ms,
  JM step nexit silent MR RT (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind m (fun a => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret a)) s Q Σ ms -> JM step nexit silent MR RT m s Q Σ ms.
Proof.
  intros A m s Q Σ ms H c HG. pose proof (H c HG) as HJ. unfold J in HJ |- *.
  assert (E : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind m (fun a => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret a) s = m s).
  { rewrite (mbind_bind (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)). rewrite <- (bind_ret_r_eq (m s)) at 2. f_equal.
    apply FunctionalExtensionality.functional_extensionality. intros x; destruct x as [|[a0 s0']]; reflexivity. }
  rewrite <- E. exact HJ.
Qed.

(** the model's act: zlib frees the window (if any) first, then the state (rzc_specA's uncompress2 text) *)
Definition iend_actD (pw : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (ps : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState unit :=
  match pw with
  | Some q => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA q) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA ps)
  | None => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA ps
  end.

Definition iendJd_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo : Z)
    (m : mem) (S : Z) (base : list (Z * Z)) (ni ai ti no ao to : Z) (p1 p2 : list byte) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)
  : unit -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState -> rts RT -> machine_state -> Prop :=
  fun _ s' Σ' ms' =>
    (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
       /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
       /\ (exists j : list byte, rw_cells asegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j])))
    /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ'
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so s.

(** inflateEnd_cpsX's pre at J, with the model's blocks: [ps] the state's, [pw] the window's (if any) *)
Definition inflateEnd_JdStmt (R : zrepsA) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : bv 32) (m : mem) (S As : Z) (w : option Z) (base : list (Z * Z)) (is : IS za) (ni ai ti no ao to : Z)
         (p1 p2 : list byte) (lo : Z) (pw : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (ps : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps = As -> w = option_map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  Zlib_iface.zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (iend_actD pw ps) s
    (iendJd_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m S base ni ai ti no ao to p1 p2 s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_inflateEnd m).
Local Transparent the_zapi.

Theorem inflateEnd_JdA : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflateEnd_JdStmt R.
Proof using AR__ step nexit silent MR RT AF AXF FREEC MR_mat.
  intros R RD. unfold inflateEnd_JdStmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As w base is ni ai ti no ao to p1 p2 lo pw ps st.
  intros EPS EW -> -> PUB ZR LV SOK ENV CRED.
  rewrite RD in ZR. destruct ZR as (L & sa & EQ & ES & IQ & IR & TY & PT).
  revert EPS. destruct (ichunks_eq_inv L sa w As (eq_sym EQ)) as (EAs & HW). subst As. intros EPS.

  assert (MODE : 16180 <= is_mode sa <= 16211).
  { destruct IR as (_ & _ & HINV & _). destruct HINV as (_ & _ & HMF). pose proof (MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM. lia. }
  clear IR TY PT RD.
  destruct IQ as ((dt & p3 & resv & ZQ) & ISTm). destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM & CEIL).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (ist_lay _ _ _ _ _ ISTm) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (il_As L, 7176) (rt_live RT Σ)) by (rewrite LV, EQ; apply in_or_app; left; apply ichunks_state).
  pose proof (af_live_range RT AF Σ m (il_As L) 7176 ART0 INs) as (_ & AsR & _).
  assert (G_LO : lo + 0x20000 <= sp_) by (unfold STACK_WIN in *; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (G_SLO : S + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AsLO : il_As L + 7176 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AwLO : is_window_blk sa <> None -> il_Aw L + 32768 <= lo).
  { intros NE. assert (INw : In (il_Aw L, 32768) (rt_live RT Σ))
      by (rewrite LV, EQ; apply in_or_app; left; rewrite <- (ichunks_eq_wsz L sa w (il_As L) (eq_sym EQ) NE); apply ichunks_window; exact NE).   (* [N4a] *)
    pose proof (af_live_range RT AF Σ m (il_Aw L) 32768 ART0 INw) as (_ & AwR & _). unfold STACK_WIN in *; lia. }

  assert (CELLS : rw_cells asegs m S (strm_cells (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to (il_As L))).
  { unfold strm_cells. apply (rw_cells_app m S). split; [exact PUB|]. cbn [cells_size csize Nat.add zs_pub]. rewrite <- ES. exact ZQ. }
  assert (ZS : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  pose proof (ist_A _ _ _ _ _ ISTm) as GA.

  pose proof (iend_w1 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO G_AwLO MODE
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS ZS GA) as W.
  rewrite <- ESP in W. unfold e_inflateEnd. change 676248 with ZA_INFLATE_END.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms1 (m1 & x12 & x13 & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1 & ZS1 & GA1).
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }

  set (FRC := iend_saved s6 s5 s4 s3 s2 s1 s0 ra) in FRc1.
  set (SC := strm_cells (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to (il_As L)) in *.
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).
  assert (SH14 : shad S + 14 <= shad (f + fs_size k)).
  { rewrite <- (shad_add8 S 14 S8). apply shad_mono. lia. }
  pose proof (shad_mono f S Hf1) as SHf.
  assert (KEEPT : forall live' (ma mb : mem), rt_pres live' (rt_frames RT Σ) (sp_ + -64) ma mb ->
    (rw_cells asegs ma (sp_ + -64) FRC -> rw_cells asegs mb (sp_ + -64) FRC)
    /\ (rw_cells asegs ma S SC -> rw_cells asegs mb S SC)
    /\ (zsh asegs ma S 14 -> zsh asegs mb S 14)).
  { intros live' ma mb PR. split; [| split].
    - intros H. apply (rw_cells_agree asegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst FRC. unfold iend_saved. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. left. subst FRC. unfold iend_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia.
    - intros H. apply (rw_cells_agree asegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst SC. unfold strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      + intros x Hx. subst SC. unfold strm_cells, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        right; right; right; left. exists f, k. split; [exact INf| lia].
    - intros H. apply (zsh_agree asegs ma mb S 14 H). intros a Ha. apply PR. unfold wa. rewrite unsigned_lit by (unfold shad, SHB in *; lia).
      right; right; right; right. exists f, k. split; [exact INf|]. change (Z.of_nat 14) with 14 in Ha. lia. }

  assert (HB : forall (a : word) live', aclient base (rt_frames RT Σ) sp_ (bv_unsigned a) -> (forall e, In e base -> In e live') ->
               aclient live' (rt_frames RT Σ) (sp_ + -64) (bv_unsigned a)).
  { intros a live' Ha HL. apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| exact HL| auto| lia]. }
  subst w. destruct pw as [q|]; cbn [option_map iend_actD] in HW, LV, EQ |- *.
  -
    destruct HW as (NEW & EAw). rewrite EAw in LV, EQ. destruct (is_window_blk sa) as [wb|] eqn:EWB; [| exfalso; apply NEW; reflexivity].
    cbn [win_addr]. specialize (G_AwLO ltac:(discriminate)). specialize (Rw ltac:(discriminate)).
    pose proof (iwsz_nonneg sa) as IWN.
    cbn [i_chunks z_wsize z_isize the_zapi zinst app] in LV.

    pose proof (iend_ww sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  ra t0 t1 t2 x12 x13 a4 a5 a6 a7 s6 t3 t4 t5 t6 (il_Aw L) F fc m1 MI1 CELLS1 ZS1 ltac:(lia)) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms2 ->.
    (* free(window) at J *)
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA. rewrite EAw, EPS.
    eapply (JM_bind step nexit silent MR RT).
    { apply (FREEC Σ (wz IEND_RA1) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (il_Aw L)) (wz (il_Aw L)) (wz 0) (wz ZA_ZCFREE) a4 a5 a6 a7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz S) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st
               (il_Aw L) 32768 lo).
      - rewrite LV. left. reflexivity.
      - reflexivity.
      - reflexivity.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA1; lia). unfold IEND_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
    intros u1 st1 Σ1 ms3 (v1 & m2 & RS3 & (ART2 & MI2 & ST2) & PRES2 & LV1 & FRS1 & SP1 & VS1 & CR1 & SO1).
    destruct RS3 as (u0 & u1' & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU64 in ST2, PRES2.
    rewrite LV in LV1. rewrite (live_remove_hd (il_Aw L) 32768) in LV1 by (exact (xf_live_nodup RT AXF Σ m [] (il_Aw L) 32768 _ ART0 LV)).
    destruct (KEEPT _ m1 m2 PRES2) as (K1 & K2 & K3).
    pose proof (K1 FRc1) as FRc2. pose proof (K2 CELLS1) as CELLS2. pose proof (K3 ZS1) as ZS2. clear K1 K2 K3 FRc1 CELLS1 ZS1 GA1.
    assert (INs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).

    pose proof (iend_w2 sp_ S gp (wz TP_A) s7 s8 s9 s10 s11 u0 u1' u2 v1 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 MI2) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms4 ->.
    subst SC.
    pose proof (iend_w3 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  (wz IEND_RA1) u0 u1' u2 b1 b2 b3 b4 b5 b6 b7 (wz S) u3 u4 u5 u6 F2 fc m2 MI2 CELLS2 ZS2) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms5 (x11f & -> & _).
    (* free(state) at J, then the machine's return *)
    apply JM_ret_r.
    eapply (JM_bind step nexit silent MR RT).
    { apply (FREEC Σ1 (wz IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) u0 u1' u2 (wz (S + 56)) (wz (S + 72)) (wz (il_As L)) (wz (il_As L)) (wz ZA_ZCFREE) b3 b4 b5 b6 b7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz S) s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 st1
               (il_As L) 7176 lo).
      - exact INs1.
      - reflexivity.
      - reflexivity.
      - exact ART2.
      - exact MI2.
      - unfold call_ok. rewrite EU64, SP1. split; [exact ST2|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA2; lia). unfold IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
    intros u2' st2 Σ2 ms6 (v2 & m3 & RS6 & (ART3 & MI3 & ST3) & PRES3 & LV2 & FRS2 & SP2 & VS2 & CR2 & SO2).
    destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU64 in ST3, PRES3. rewrite FRS1 in PRES3. rewrite FRS1 in FRS2. rewrite SP1 in SP2. rewrite CR1 in CR2. rewrite VS1 in VS2. rewrite SO1 in SO2.
    rewrite LV1 in LV2. rewrite (live_remove_hd (il_As L) 7176) in LV2 by (exact (xf_live_nodup RT AXF Σ1 m2 [] (il_As L) 7176 _ ART2 LV1)).
    destruct (KEEPT _ m2 m3 PRES3) as (K1 & K2 & K3).
    pose proof (K1 FRc2) as FRc3. pose proof (K2 CELLS2) as CELLS3. pose proof (K3 ZS2) as ZS3. clear K1 K2 K3 FRc2 CELLS2 ZS2.

    subst FRC.
    pose proof (iend_w4 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 (wz S) w3 w4 w5 w6 s6 s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ST3 FRc3 CELLS3 ZS3) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms7 (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
    apply JM_ret. unfold iendJd_post.
    split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| split; [exact VS2| split; [rewrite CR2; unfold ZA_END_COST; lia| exact SO2]]]]]].
    exists m4. split; [rewrite ESP; exact RS4|].
    split.
    { split; [| split; [exact MI4| exact ST4]].
      apply (ART_of_munch RT AF Σ2 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP2; exact LOW| exact MU4| exact WM4|].
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS2. split; [exact INf| lia]. }
    split.
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
      pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; do 2 right; exact He) ltac:(auto) Ha) as AL.
      rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
      rewrite (PRES3 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV2; exact He]).
      rewrite (PRES2 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV1; right; exact He]).
      apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
    unfold strm_cells in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
    destruct (rw_cells_forget asegs m4 _ _ REST4) as (j & Hj). exists j. apply rw_cells_app. split; [exact PUB4|].
    cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
  -
    cbn [win_addr]. rewrite HW. cbn [win_addr]. cbn [i_chunks z_wsize z_isize the_zapi zinst app] in LV.

    subst SC.
    pose proof (iend_w3 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  ra t0 t1 t2 (wz 0) x12 x13 a4 a5 a6 a7 s6 t3 t4 t5 t6 F fc m1 MI1 CELLS1 ZS1) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms5 (x11f & -> & _).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA. rewrite EPS.
    apply JM_ret_r.
    eapply (JM_bind step nexit silent MR RT).
    { apply (FREEC Σ (wz IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (il_As L)) (wz (il_As L)) (wz ZA_ZCFREE) x13 a4 a5 a6 a7
               (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st
               (il_As L) 7176 lo).
      - exact INs.
      - reflexivity.
      - reflexivity.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA G_LO. Z.div_mod_to_equations. lia.
      - apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold IEND_RA2; lia). unfold IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
    intros u2' st2 Σ2 ms6 (v2 & m3 & RS6 & (ART3 & MI3 & ST3) & PRES3 & LV2 & FRS2 & SP2 & VS2 & CR2 & SO2).
    destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU64 in ST3, PRES3.
    rewrite LV in LV2. rewrite (live_remove_hd (il_As L) 7176) in LV2 by (exact (xf_live_nodup RT AXF Σ m [] (il_As L) 7176 _ ART0 LV)).
    destruct (KEEPT _ m1 m3 PRES3) as (K1 & K2 & K3).
    pose proof (K1 FRc1) as FRc3. pose proof (K2 CELLS1) as CELLS3. pose proof (K3 ZS1) as ZS3. clear K1 K2 K3 FRc1 CELLS1 ZS1 GA1.

    subst FRC.
    pose proof (iend_w4 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (iz_z is) p1 p2 p3 dt resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                  v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 s6 w3 w4 w5 w6 s6 s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ST3 FRc3 CELLS3 ZS3) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
    intros ms7 (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
    apply JM_ret. unfold iendJd_post.
    split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| split; [exact VS2| split; [rewrite CR2; unfold ZA_END_COST; lia| exact SO2]]]]]].
    exists m4. split; [rewrite ESP; exact RS4|].
    split.
    { split; [| split; [exact MI4| exact ST4]].
      apply (ART_of_munch RT AF Σ2 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP2; exact LOW| exact MU4| exact WM4|].
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS2. split; [exact INf| lia]. }
    split.
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
      pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; right; exact He) ltac:(auto) Ha) as AL.
      rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
      rewrite (PRES3 a) by (apply (HB a); [exact Ha| intros e He; rewrite LV2; exact He]).
      apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
    unfold strm_cells in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
    destruct (rw_cells_forget asegs m4 _ _ REST4) as (j & Hj). exists j. apply rw_cells_app. split; [exact PUB4|].
    cbn [cells_size csize Nat.add app length] in Hj |- *. exact Hj.
Qed.
End IENDJD.
