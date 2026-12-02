(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzBW.PGzsetparamsB — gzsetparams on gzio's ASan image
(* reloc_lits: moved to the unpatched link (gzio5a) *)

    gzsetparams (ASan 0x8ac40), fk = 0, as GzC2W/PGzSetparams on plain.  An 80-byte frame saving ra and s0..s7,
    pushed first, no fake frame; Z_STREAM_ERROR (-2) for NULL, a handle not writing, in error or direct; 0 when the
    level and strategy are already the handle's; a pending seek clears seek and runs gz_zero(state, skip); with the
    buffers allocated, gz_comp(state, Z_BLOCK) when input is pending, then deflateParams(strm, level, strategy)
    (its result ignored); then the level and strategy stored and 0; a failed gz_zero gives the handle's err (gz_comp
    cannot fail once the buffers exist).  [gzsetparams_okA : GzWriteContractsB.gzsetparams_stmtAr]: the callees by
    their A statements ([gz_zero_stmtA], [gz_comp_stmt2A], GzDeflCallsB [dparams_cspecA], whose
    [dhome] premise [sp_dhome] gives from the handle's allocations); the handle after deflateParams by
    GzAW.GzDeflKitA's [rel_deflA].  The credit is GzAW.GzCreditA's [cr_flusho] (as gzflush) plus deflateParams'
    [KP].  Beside the callees, the instance gives [gunr_munr] and [Hzrd_weak] (deflateParams' flag back at the
    handle's). *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.  (* B (UBSan): the handle alignment arm (ubr) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzDeflCallsB GzDeflKitB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** GzP.GzComp's [gz_ok_err], word for word: GzComp walks the A image, so the B text does not import it. *)
Lemma gz_ok_errB {ptr DS IS : Type} : forall (g g' : gzst ptr DS IS) err,
  gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof.
  intros g g' err Hok (h' & e' & mg' & -> & He & Hh) Herr.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.

Section Gzsetparams.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable stack_of : gz_fn -> Z.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGzsetparams.
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

(** errno's cell across a call with no client writes. *)
Lemma sp_errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzsetparams' saved registers in its frame from sp - 80 (sp - 80 itself is never written). *)
Definition sp_frame (junk : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** gzsetparams' post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition sp_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0))
               (fun r0 s0' m0' a0' => res_api f 0 file r0 s0' m0' a0' /\ sz_keep f (fst r0) /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at 0x8ae4c (the result from a3; ra, s0..s7 back; the frame popped; the return), at runtime state
    [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma sp_exit : forall (f : option G) (file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (junk : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -80)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  res_api f 0 file r s2' m2 a0 -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (sp_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b3a8) fc None m2 (seg_rom bsegs)).
Proof using Hlaws client.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a0 a1 a2
         a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART
         Hmi Hstk HR Hszk Herrno Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. unfold sp_frame in Hsfr.
  cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  unfold sp_frame in FR.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact (conj KR (conj Hszk Herrno))].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The prologue 0x8b87c..0x8b8a8: the frame (80 bytes, ra and s0..s7 stored), s4 := a0, a0 := -2 (Z_STREAM_ERROR). *)
Lemma sp_pro : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  stk bsegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m1 : mem) (junk : list byte),
                ms' = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3
                              a0 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x9b1d0) fc None m1 (seg_rom bsegs)
                /\ munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
                /\ stk bsegs m1 lo (bv_unsigned sp + -80)
                /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x9b1a0 m).
Proof using.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
         Hst Hlo Hsp63 Hmi.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold entry_st.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact Hst| exact FR].
Qed.

(** The returns that keep the handle (NULL, not writing / an error / direct, the same level and strategy): the
    prologue, a middle walk to the epilogue with the result [v] in a3 and memory unchanged, the epilogue. *)
Lemma sp_early : forall (f : option G) (file v : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 ->
  lo <= bv_unsigned sp - stack_of FGzsetparams -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  - 2 ^ 63 <= v < 2 ^ 63 -> errno_cellA m ->
  (forall m1 : mem, ART RT Σ m1 -> mem_inv bsegs m1 -> gzf s m1 file f ->
     evt bsegs (fun ms' => exists s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7', ms' =
                  MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' (wz v) a1' a2' a3' a4' a5' a6' a7'
                          s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
                     F (wz 0x9b3a8) fc None m1 (seg_rom bsegs))
       (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 a0 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (wz 0x9b1d0) fc None m1 (seg_rom bsegs))) ->
  evt bsegs (sp_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, v) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x9b1a0 m).
Proof using Hclkeep Hcl_errno Hstk_rt AF Hzri Hzrd Hlaws client.
  intros f file v ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv Hat Hlo Hfc HART Hcall Hapi Hv Herrno MID.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  destruct Hat as [Hf Ha0].
  eapply evt_cut; [exact (sp_pro ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc m lo Hst ltac:(lia) Hsp63 Hmi)|].
  intros ms1 (m1 & junk & -> & MU & WM & Hmi1 & Hstk1 & FR).
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) HART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned f) sp (wz (bv_unsigned sp + -80)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM Hmi1) as Henv1.
  destruct (Lown c s m m1 (owned f) sp tp lo Henv0 MUo WM Hmi1) as [_ Hfr0].
  assert (Hf1 : gzf s m1 file f).
  { destruct f as [g|]; [| exact Hf].
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 file g Hf
             (proj1 (Hapi g eq_refl)) Hk0). }
  eapply evt_cut; [exact (MID m1 HART1 Hmi1 Hf1)|].
  intros ms2 (s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6' & s7' & ->).
  rewrite <- Esp in Hstk1, FR.
  eapply (sp_exit f file (f, v) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m m1 lo
            ra t0 t1 t2 s0' s1' (wz v) a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' t3 t4 t5 t6 F fc junk).
  - exact Henv0.
  - exact Henv1.
  - exact Htp.
  - exact Hlive.
  - exact Hcl.
  - exact Hcf.
  - exact Hbd.
  - exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I)).
  - rewrite Esp in FR. exact FR.
  - exact HART1.
  - exact Hmi1.
  - rewrite Esp in Hstk1. exact Hstk1.
  - unfold res_api, res_file. cbn [fst snd].
    split; [split; [rewrite gzw_wz; reflexivity| destruct f; [exact Hf1| exact I]]|].
    split; [lia|]. split; [apply gz_step_same; lia| exact Hapi].
  - exact (sz_keep_refl _).
  - exact (sp_errno_frame c s s m m1 sp Hfr0 Herrno).
  - exact Hfc.
  - lia.
  - exact Hsp63.
Qed.

End Gzsetparams.

(** The body, from the NULL test (0x8ac6c).  The state's shadow reads come from the runtime (the state block is a
    live chunk, 8-aligned), as in GzBW/PGzputcB; the shadow base from the GOT ([af_client_consts]). *)
Section Body.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos fd path size want inp outp how start eof past reset skip msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd mode direct level strategy seek err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

Variable ag : Z.
Hypothesis Hag31 : - 2 ^ 31 <= ag < 2 ^ 31.
Hypothesis Hag : firstn 4 (skipn 8 pad0) = le4 (wz ag).

(** Reads the shadow byte of the word at [X] (zero: [acc_zero_byte]), and the shift's bound. *)
Local Ltac spr Hacc m X :=
  let SH := fresh "SH" in let RD := fresh "RD" in let Hb := fresh "Hb" in
  pose proof (acc_zero_byte m _ _ X Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound X 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs m _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD;
  assert (Hb : 0 <= X ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia);
  clear SH.

(** The state at 0x8b8ac: a0 = -2, s4 = the state block. *)
Local Notation st0 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz 0x9b1d0) fc None m (seg_rom bsegs)).

(** Not writing, an error with no stall, or direct: Z_STREAM_ERROR (a0 = -2, set before the test), to the epilogue. *)
Lemma sp_wnot : forall (Σ : rts RT) (mode direct level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd mode direct level strategy seek err) -> - 2 ^ 31 <= mode < 2 ^ 31 ->
  - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
  (mode <> GZ_WRITE \/ (err <> 0 /\ ag = 0) \/ direct <> 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists s0' a3' a4' a5' s5' s6', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0' s1 (wz (-2)) a1 a2 a3' a4' a5' a6 a7 s2 s3 (wz A) s5' s6' s7 s8 s9 s10 s11
              t3 t4 t5 t6)
         F (wz 0x9b3a8) fc None m (seg_rom bsegs))
    (st0 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH Hmd He Hd HN MI.
  pose proof (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  unfold gz_head in GH. unfold GZ_WRITE in HN.
  rewrite Hag in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 24). spr Hacc m (A + 120). spr Hacc m (A + 76). spr Hacc m (A + 64).
  clear Hacc.
  zstep. br K0.
  (* B (UBSan) 0x9b214..0x9b218: and a3,s4,7; bnez a3 (the handle alignment; the trap arm closed by HA8) *)
  zstep. zstep. ubr Kal.
  zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  1: (apply evt_done; do 6 eexists; reflexivity).
  apply mod64_int_eq_l in K2; [|lia|lia].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  - (* err = 0 *)
    apply mod64_int_eq_l in K4; [|lia|lia].
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    + apply evt_done; do 6 eexists; reflexivity.
    + exfalso. apply mod64_int_eq_l in K6; [|lia|lia].
      destruct HN as [HN|[[HN HN']|HN]]; [exact (HN K2)| exact (HN K4)| exact (HN K6)].
  - (* err <> 0: the stall *)
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite ?sx32_wz by lia.
    zstep. brf K6.
    + apply evt_done; do 6 eexists; reflexivity.
    + zstep. zstep. zstep. zstep. zstep. first [if_lit | br K7].
      zstep. rewrite sx32_wz by lia.
      zstep. brf K8.
      * apply evt_done; do 6 eexists; reflexivity.
      * exfalso. apply mod64_int_eq_l in K8; [|lia|lia].
        destruct HN as [HN|[[HN HN']|HN]]; [exact (HN K2)| | exact (HN K8)].
        apply K6. rewrite HN'. reflexivity.
Qed.

(** Writing, no error stall, not direct: to gz_error's call (state, 0, 0), the level in s2, the strategy in s1. *)
Lemma sp_wcall : forall (Σ : rts RT) (level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (err = 0 \/ ag <> 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a3' a4' a5', ms' =
      MS (mkR (wz 0x9b278) sp gp tp t0 t1 t2 (wz (A + 120)) a2 (wz A) (wz 0) (wz 0) a3' a4' a5' a6 a7 a1 s3 (wz A)
              (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x88d4c) fc None m (seg_rom bsegs))
    (st0 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH He HE MI.
  pose proof (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  unfold gz_head in GH. unfold GZ_WRITE in *.
  rewrite Hag in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 24). spr Hacc m (A + 120). spr Hacc m (A + 76). spr Hacc m (A + 64).
  clear Hacc.
  zstep. br K0.
  (* B (UBSan) 0x9b214..0x9b218: and a3,s4,7; bnez a3 (the handle alignment; the trap arm closed by HA8) *)
  zstep. zstep. ubr Kal.
  zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  - zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. first [if_lit | br K6].
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 3 eexists. reflexivity.
  - zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. rewrite ?sx32_wz by lia.
    zstep. brf K6.
    + exfalso. apply mod64_int_eq_l in K6; [|lia|lia]. destruct HE as [HE|HE]; [apply K4; rewrite HE; reflexivity| exact (HE K6)].
    + zstep. zstep. zstep. zstep. zstep. first [if_lit | br K7].
      zstep. rewrite sx32_wz by lia.
      zstep. first [if_lit | br K8].
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done. do 3 eexists. reflexivity.
Qed.


(** The body's state from gz_error's return on: s0 = err's address, s1 = the strategy, s2 = the level, s4 = the state
    block, s5 = the shadow base, s6 = err's shadow byte's address. *)
Local Notation bs ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m pc lv st :=
  (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 a1 a2 a3 a4 a5 a6 a7 (wz lv) s3 (wz A) (wz 2147450880)
          (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz pc) fc None m (seg_rom bsegs)).

(** The level and strategy against the handle's (0x8b94c), the same: 0, to the epilogue. *)
Lemma sp_wsame : forall (Σ : rts RT) (level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m ->
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 ->
  evt bsegs (fun ms' => exists a3', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz strategy) (wz 0) (wz A) (wz strategy) a3' a4 a5 a6 a7
              (wz level) (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880))
              (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x9b3a8) fc None m (seg_rom bsegs))
    (bs ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b278 level strategy).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH MI Hl Hs.
  unfold gz_head in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 96). spr Hacc m (A + 100).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  brf K2.
  { exfalso. apply K2. first [reflexivity | lia]. }
  zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep.
  brf K4.
  { exfalso. apply K4. first [reflexivity | lia]. }
  zstep. zstep.
  apply evt_done. do 1 eexists. reflexivity.
Qed.

(** A new level or strategy: to the skip test (0x8b994), the state block in a1, the level's address in s3. *)
Lemma sp_wdiff : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m ->
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 -> - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  (lv <> level \/ st <> strategy) ->
  evt bsegs (fun ms' => exists a0' a2' a3', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0' (wz A) a2' a3' a4 a5 a6 a7 (wz lv) (wz (A + 96))
              (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10
              s11 t3 t4 t5 t6)
         F (wz 0x9b2c0) fc None m (seg_rom bsegs))
    (bs ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b278 lv st).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH MI Hl Hs Hlv Hst HN.
  unfold gz_head in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 96). spr Hacc m (A + 100).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  - apply evt_done. do 3 eexists. reflexivity.
  - zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K4.
    + apply evt_done. do 3 eexists. reflexivity.
    + exfalso. apply mod64_int_eq_l in K2; [|lia|lia]. apply mod64_int_eq_l in K4; [|lia|lia].
      change 18446744073709551616 with (2 ^ 64) in K2, K4.
      assert (E2 : lv = level).
      { destruct (Z_lt_le_dec level 0) as [Hn|Hp];
          [replace (level mod 2 ^ 64) with (level + 2 ^ 64) in K2 by (apply Z.mod_unique with (-1); lia); lia
          | rewrite Z.mod_small in K2 by lia; lia]. }
      assert (E4 : st = strategy).
      { destruct (Z_lt_le_dec strategy 0) as [Hn|Hp];
          [replace (strategy mod 2 ^ 64) with (strategy + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
          | rewrite Z.mod_small in K4 by lia; lia]. }
      destruct HN as [HN|HN]; [exact (HN E2)| exact (HN E4)].
Qed.

(** The skip test (0x8b994): a pending skip, to gz_zero's call (state in a0). *)
Lemma sp_wskipz : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m -> skip <> 0 ->
  - 2 ^ 63 <= skip < 2 ^ 63 ->
  evt bsegs (fun ms' => exists a2', ms' =
      MS (mkR (wz 0x9b2e4) sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz A) (wz A) a2' a3 a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x99320) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 (wz A) a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
            (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b2c0) fc None m (seg_rom bsegs)).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH MI Hsk Hskr.
  unfold gz_head in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 112).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. brf K2.
  1: (exfalso; apply mod64_int_eq_l in K2; [|lia|lia]; exact (Hsk K2)).
  zstep. zstep.
  apply evt_done. do 1 eexists. reflexivity.
Qed.

(** The skip test, no pending skip: to the size test (0x8b9c4). *)
Lemma sp_wskip0 : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m -> skip = 0 ->
  evt bsegs (fun ms' => exists a2', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz 0) (wz A) a2' a3 a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x9b2f0) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 (wz A) a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
            (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b2c0) fc None m (seg_rom bsegs)).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros until m. intros HA IN GH MI Hsk.
  unfold gz_head in GH. subst skip.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 112).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | if_true | br K2].
  apply evt_done. do 1 eexists. reflexivity.
Qed.

(** 1.4: from gz_error's return (0x8b94c), a new level or strategy and a pending skip: to gz_zero's entry. *)
Lemma sp_wdz : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m ->
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 -> - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  (lv <> level \/ st <> strategy) -> skip <> 0 -> - 2 ^ 63 <= skip < 2 ^ 63 ->
  evt bsegs (fun ms' => exists a2' a3', ms' =
      MS (mkR (wz 0x9b2e4) sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz A) (wz A) a2' a3' a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880))
              (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x99320) fc None m (seg_rom bsegs))
    (bs ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b278 lv st).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m HA IN GH MI Hl Hs Hlv Hst HN Hsk Hskr.
  eapply evt_cut; [exact (sp_wdiff Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7
                            s8 s9 s10 s11 t3 t4 t5 t6 F fc m HA IN GH MI Hl Hs Hlv Hst HN)|].
  intros ms (a0' & a2' & a3' & ->).
  eapply evt_mono; [exact (sp_wskipz Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0' a2' a3' a4 a5 a6 a7
                             (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m HA IN GH MI Hsk Hskr)|].
  intros ms (a2'' & ->). exists a2'', a3'. reflexivity.
Qed.

(** 1.4: from gz_error's return (0x8b94c), a new level or strategy and no pending skip: to the size test (0x8b9c4). *)
Lemma sp_wd0 : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m ->
  - 2 ^ 31 <= level < 2 ^ 31 -> - 2 ^ 31 <= strategy < 2 ^ 31 -> - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  (lv <> level \/ st <> strategy) -> skip = 0 ->
  evt bsegs (fun ms' => exists a2' a3', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz 0) (wz A) a2' a3' a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880))
              (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x9b2f0) fc None m (seg_rom bsegs))
    (bs ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b278 lv st).
Proof using HAh HA0 HA8 AF Hag Hag31.
  intros Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m HA IN GH MI Hl Hs Hlv Hst HN Hsk.
  eapply evt_cut; [exact (sp_wdiff Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7
                            s8 s9 s10 s11 t3 t4 t5 t6 F fc m HA IN GH MI Hl Hs Hlv Hst HN)|].
  intros ms (a0' & a2' & a3' & ->).
  eapply evt_mono; [exact (sp_wskip0 Σ lv st level strategy seek err ra sp gp tp t0 t1 t2 a0' a2' a3' a4 a5 a6 a7
                             (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m HA IN GH MI Hsk)|].
  intros ms (a2'' & ->). exists a2'', a3'. reflexivity.
Qed.

(** gz_zero's return (0x8b9b8): -1 to the error path (0x8ba54), 0 to the size test (0x8b9c4). *)
Lemma sp_wzret : forall (r : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  r = 0 \/ r = -1 ->
  evt bsegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (gzw r) (wz A) (wz (-1)) a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6)
         F (wz (if r =? -1 then 0x9b380 else 0x9b2f0)) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (gzw r) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz A) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b2e4) fc None m (seg_rom bsegs)).
Proof using HA0.
  intros r ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hr.
  rewrite gzw_wz.
  destruct Hr as [-> | ->].
  - zstep. zstep. zstep. first [if_lit | br K1].
    apply evt_done. reflexivity.
  - zstep. zstep. zstep. first [if_lit | br K1].
    apply evt_done. reflexivity.
Qed.

Local Notation szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m pc lv st :=
  (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 (wz A) a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
          (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz pc) fc None m (seg_rom bsegs)).

(** The size test from 0x8b9c4, no buffers: to the stores (0x8ba28). *)
Lemma sp_wsz0 : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m -> size = 0 ->
  evt bsegs (fun ms' => exists a0' a2', ms' =
      szs ra sp gp tp t0 t1 t2 a0' a2' a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b354 lv st)
    (szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b2f0 lv st).
Proof using HAh HA0 AF.
  intros until m. intros HA IN GH MI Hs0.
  unfold gz_head in GH. subst size.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 40).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | if_true | br K2].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** A buffer set, no input pending: to deflateParams' call (0x8ba14). *)
Lemma sp_wain0 : forall (Σ : rts RT) (lv st level strategy seek err ni ti no ao to : Z) (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> mem_inv bsegs m -> 0 < size < 2 ^ 31 ->
  evt bsegs (fun ms' => exists a0' a2', ms' =
      szs ra sp gp tp t0 t1 t2 a0' a2' a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b340 lv st)
    (szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b2f0 lv st).
Proof using HAh HA0 AF.
  intros until m. intros HA IN GH ZS MI Hsz.
  unfold gz_head in GH. unfold zs_head in ZS.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 40). spr Hacc m (A + 144).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  1: (exfalso; first [lia | (rewrite Z.mod_small in K2 by lia; lia)]).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true | br K4].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** A buffer set, input pending: to gz_comp's call (state, Z_BLOCK). *)
Lemma sp_wtocomp : forall (Σ : rts RT) (lv st level strategy seek err ni ai ti no ao to : Z) (p1 p2 : list byte)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to p1 p2) -> mem_inv bsegs m -> 0 < size < 2 ^ 31 ->
  0 < ai < 2 ^ 31 ->
  evt bsegs (fun ms' => exists a2', ms' =
      MS (mkR (wz 0x9b334) sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz A) (wz 5) a2' a3 a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x9a984) fc None m (seg_rom bsegs))
    (szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b2f0 lv st).
Proof using HAh HA0 AF.
  intros until m. intros HA IN GH ZS MI Hsz Hai.
  unfold gz_head in GH. unfold zs_head in ZS.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 40). spr Hacc m (A + 144).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  1: (exfalso; first [lia | (rewrite Z.mod_small in K2 by lia; lia)]).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite ?sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; first [lia | (rewrite Z.mod_small in K4 by lia; lia)]).
  zstep. zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_comp's return (0x8ba08): -1 to the error path (0x8ba70), 0 to deflateParams' call (0x8ba14). *)
Lemma sp_wcret : forall (r : Z) (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lv st : Z) F fc (m : mem),
  r = 0 \/ r = -1 ->
  evt bsegs (fun ms' => ms' =
      szs ra sp gp tp t0 t1 t2 (gzw r) (wz (-1)) a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
        (if r =? -1 then 0x9b39c else 0x9b340) lv st)
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (gzw r) a1 a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
            (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b334) fc None m (seg_rom bsegs)).
Proof using.
  intros r ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 lv st F fc m Hr.
  rewrite gzw_wz.
  destruct Hr as [-> | ->].
  - zstep. zstep. zstep. first [if_lit | br K1].
    apply evt_done. reflexivity.
  - zstep. zstep. zstep. first [if_lit | br K1].
    apply evt_done. reflexivity.
Qed.

(** deflateParams' call (0x8ba14): strm = state + 136, the level, the strategy. *)
Lemma sp_wtodp : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lv st : Z) F fc (m : mem),
  evt bsegs (eq (MS (mkR (wz 0x9b350) sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz (A + 136)) (wz lv) (wz st) a3 a4 a5
                         a6 a7 (wz lv) (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8
                         s9 s10 s11 t3 t4 t5 t6)
                    F (wz 0x9d9c8) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 (wz A) a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
            (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b340) fc None m (seg_rom bsegs)).
Proof using.
  intros. zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** deflateParams' return (0x8ba24): mv a1,s4, to the stores (0x8ba28). *)
Lemma sp_wdpret : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lv st : Z) F fc (m : mem),
  evt bsegs (eq (szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 0x9b354 lv st))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) a0 a1 a2 a3 a4 a5 a6 a7 (wz lv) (wz (A + 96)) (wz A)
            (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b350) fc None m (seg_rom bsegs)).
Proof using.
  intros. zstep.
  apply evt_done. reflexivity.
Qed.

(** The end (0x8ba28): level and strategy stored (behind their checks), 0, to the epilogue. *)
Lemma sp_wfin : forall (Σ : rts RT) (lv st level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd GZ_WRITE 0 level strategy seek err) -> mem_inv bsegs m ->
  - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  evt bsegs (fun ms' => exists (a2' : word) (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) (wz st) (wz 0) (wz (A + 100)) a2' a3 a4 a5 a6 a7 (wz lv)
              (wz (A + 96)) (wz A) (wz 2147450880) (wz ((A + 120) ≫ 3 + 2147450880))
              (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz 0x9b3a8) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (hd GZ_WRITE 0 lv st seek err)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (szs ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 (wz ((A + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m
       0x9b354 lv st).
Proof using HAh HA0 AF.
  intros until m. intros HA IN GH MI Hlv Hst.
  unfold gz_head in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 96).
  clear Hacc.
  assert (Hb2 : 0 <= (A + 100) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K1].
  zstep.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end).
  pose proof (art_live_store RT AF Σ m m1 _ _ A (A + 136) HA IN ltac:(lia) ltac:(lia) MU WM) as HA1.
  pose proof (af_acc_live RT AF Σ m1 _ _ HA1 IN) as (_ & Hacc).
  spr Hacc m1 (A + 100).
  clear Hacc.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|]. split; [eassumption|]. split; [exact MU|].
  split; [exact WM| assumption].
Qed.

(** The error path from 0x8ba54 (gz_zero failed) or 0x8ba70 (gz_comp failed): err's shadow byte, err itself into a0,
    to the epilogue. *)
Lemma sp_werr : forall (Σ : rts RT) (pc mode direct level strategy seek err : Z)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> pc = 0x9b380 \/ pc = 0x9b39c ->
  rw_cells bsegs m A (hd mode direct level strategy seek err) -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) s1 (wz err) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b3a8) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz (A + 120)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (wz ((A + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom bsegs)).
Proof using HAh HA0 AF.
  intros until m. intros HA IN Hpc GH He MI.
  unfold gz_head in GH.
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  spr Hacc m (A + 120).
  clear Hacc.
  destruct Hpc as [-> | ->].
  - zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. reflexivity.
  - zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. reflexivity.
Qed.

End Body.

(** The contract: gzsetparams' walks composed, by its model path. *)
Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzsetparams = 0x9b1a0.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGzsetparams.
Variable wr_ok : St -> Z -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hcri : 0 <= cr_of FGz_init.
Variables (C KC : Z) (phi : DS -> Z) (PHI0 KP : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis HKP : 0 <= KP.
(** The owned blocks are 8-aligned (PGzgetcOkB's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
(** The callees: gz_comp once the buffers exist ([gz_comp_stmt2A], gzflush's pair), deflateParams by [GzDeflCallsB.dparams_cspecA]. *)
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Hypothesis Hpcz : pc_of FGz_zero = 0x99320.
Hypothesis Hstk_z : 80 + stack_of FGz_zero <= stack_of FGzsetparams.
Hypothesis Hfkz : (fk_of FGz_zero <= fk_of FGzsetparams)%nat.
Hypothesis Hlvz : (lv_of FGz_zero + lv_of FGz_error <= lv_of FGzsetparams)%nat.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hpcc : pc_of FGz_comp = 0x9a984.
Hypothesis Hstk_c : 80 + stack_of FGz_comp <= stack_of FGzsetparams.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGzsetparams)%nat.
Hypothesis Hcomp2 : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.
Variables (cpc_of cstack_of : gz_callee -> Z) (cfk_of : gz_callee -> nat).
Hypothesis Hcpc_dp : cpc_of CDeflateParams = 0x9d9c8.
Hypothesis Hstk_dp : 80 + cstack_of CDeflateParams <= stack_of FGzsetparams.
Hypothesis Hfk_dp : (cfk_of CDeflateParams <= fk_of FGzsetparams)%nat.
Hypothesis Hdparams : dparams_cspecA gops addr zrd d_tin d_tout dblocks env frame cl_live cl_frames RT nstep
                        cpc_of cstack_of cfk_of C phi KP.
(** 1.4: gz_error, called first (the stall clear). *)
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_e : 80 + stack_of FGz_error <= stack_of FGzsetparams.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzsetparams)%nat.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as PGzclose_wB). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Import Stdlib.Sorting.Permutation.

(** gz_error's split of the handle's allocations: the state block, the message, then the rest ([Orest]). *)
Definition sp_orest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma sp_owned_perm : forall g : G,
  Permutation (GzContracts.owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ sp_orest g).
Proof using.
  intros g. unfold GzContracts.owned, gz_allocs, gz_owned, sp_orest, msg_allocs.
  apply perm_skip.
  generalize (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g)) as B.
  generalize (z_allocs dblocks iblocks g) as Z0.
  destruct (g_msg g) as [[p bs]|]; intros Z0 B; cbn [app].
  - pose proof (Permutation_middle (B ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Z0 (p, zlen bs + 1)) as P.
    rewrite <- !app_assoc in P. cbn [app] in P. symmetry. exact P.
  - reflexivity.
Qed.

Lemma sp_orest_len : forall g : G, (length (sp_orest g) <= 9)%nat.
Proof using Hclkeep Hcl_errno Hcr_e Hstk_e DS Hdblen Hfk_dp Hfk_e Hfkc Hfkz Hiblen Hlvz IS cfk_of dblocks fk_of iblocks lv_of ptr.
  intros g. unfold sp_orest, z_allocs. rewrite length_app. cbn [length].
  assert (L1 : forall b : gzbuf ptr, (length (buf_allocs b) <= 1)%nat)
    by (intros b; unfold buf_allocs; destruct (b_ptr b); cbn [length]; lia).
  pose proof (L1 (g_in g)) as L1i. pose proof (L1 (g_out g)) as L1o.
  destruct (Z.eqb (g_size g) 0); [cbn [length] | rewrite length_app];
    (destruct (s_z (g_strm g));
     try (match goal with |- context [dblocks ?d] => pose proof (Hdblen d) end);
     try (match goal with |- context [iblocks ?i] => pose proof (Hiblen i) end); cbn [length] in *); lia.
Qed.

Lemma sp_err_pre : forall g : G,
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (sp_orest g))
  /\ (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
Proof using Hclkeep Hcl_errno Hcr_e Hstk_e DS Hfk_dp Hfk_e Hfkc Hfkz Hlvz IS addr cfk_of dblocks fk_of iblocks lv_of ptr.
  intros g Hd Hr.
  pose proof (sp_owned_perm g) as P. apply Permutation_cons_inv in P.
  unfold gz_fp, gz_allocs in Hd, Hr. cbn [fp_of map ivs_disjoint] in Hd, Hr. destruct Hd as [Hd _].
  inversion Hr as [|? ? _ Hr']. subst.
  change (fp_of addr (gz_owned dblocks iblocks g)) with (fp_of addr (GzContracts.owned dblocks iblocks (Some g))) in *.
  split.
  - assert (Q : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr (msg_allocs g ++ sp_orest g))).
    { eapply Permutation_Forall; [apply Permutation_map; exact P|]. cbn [fst snd] in Hd. exact Hd. }
    unfold fp_of in Q. rewrite map_app in Q. apply Forall_app in Q. exact (proj2 Q).
  - intros p bs E.
    assert (Q : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (msg_allocs g ++ sp_orest g))).
    { eapply Permutation_Forall; [apply Permutation_map; exact P| exact Hr']. }
    unfold fp_of, msg_allocs in Q. rewrite E in Q. cbn [map app] in Q. inversion Q as [|? ? Q1 _]. subst.
    cbn [fst snd] in Q1. unfold zlen in Q1. lia.
Qed.

(** 1.4: the head's pad0 bytes 8..12 hold [again] ([gunA_pad0_4444] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzA/GunHdA.v, inlined). *)
Lemma sp_again : forall (g : G) (p : list byte), (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof using Hclkeep Hcl_errno Hcr_e Hstk_e DS Hfk_dp Hfk_e Hfkc Hfkz Hlvz IS cfk_of fk_of lv_of ptr.
  intros g p L.
  do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; reflexivity.
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation spost := (sp_post addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames RT).

(** From gzsetparams' entry to gz_error's (writing, no serious error, not direct): the prologue and the tests;
    the handle and its memory unchanged; the level in s2, the strategy in s1. *)
Lemma sp_atcall : forall (g : G) (lv st : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m (addr (g_self g)) (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzsetparams -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  g_mode g = GZ_WRITE -> (g_err g = Z_OK \/ g_again g <> 0) -> g_direct g = 0 ->
  evt bsegs (fun ms' => exists (m1 : mem) (junk : list byte) (a3' a4' a5' : word), ms' =
      entry_st (wz 0x9b278) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120)) (wz st)
        (wz (addr (g_self g))) (wz 0) (wz 0) a3' a4' a5' a6 a7 (wz lv) s3 (wz (addr (g_self g))) (wz 2147450880)
        (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x88d4c m1
      /\ env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) (wz (bv_unsigned sp + -80)) tp lo
      /\ frame c s s m m1 sp []
      /\ GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m1 (addr (g_self g)) (Some g)
      /\ ART RT Σ m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
      /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) (wz lv) (wz st) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11 t3 t4 t5 t6 F fc 0x9b1a0 m).
Proof using Hclkeep Hcl_errno Hcr_e Hstk_e Hfk_dp Hfk_e cfk_of Hfkc Hlvz Hfkz Halign lv_of fk_of Hstk_rt AF Hzri Hzrd Hlaws client.
  intros g lv st ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Henv Hf Hlo HART Hcall Hapi Hmw Hew Hdir0.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst0 & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof Hf as Hf'. destruct Hf' as [[_ Hrel0] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  set (A := addr (g_self g)) in *.
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (_ & HAe & _).
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  eapply evt_cut; [exact (sp_pro ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz lv) (wz st) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                            s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo Hst0 ltac:(lia) Hsp63 Hmi)|].
  intros ms1 (m1 & junk & -> & MU & WM & Hmi1 & Hstk1 & FR).
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) HART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x1 y1] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m1).
  { eapply munch_weaken; [| exact MU]. intros x2 Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -80)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM Hmi1) as Henv1.
  destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv0 MUo WM Hmi1) as [_ Hfr0].
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf1.
  pose proof Hf1 as [[_ Hrel1] _].
  destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & _).
  assert (L16 : (16 <= length pad0)%nat) by (eapply GzHead14.head_cells_pad0_len; exact Hhead).
  pose proof (sp_again g pad0 L16) as Hagp.
  assert (Hag31 : - 2 ^ 31 <= g_again g < 2 ^ 31) by (clear - Hagain; unfold in_int in Hagain; lia).
  assert (Hhead0 : rw_cells bsegs m1 A
            (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_WRITE (g_fd g) (addr (fst (g_path g))) (g_size g)
               (g_want g) inp outp 0 how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g)
               (msg_addr addr g) (pad0_14 g pad0) pad1))
    by (rewrite <- Hmw; rewrite Hdir0 in Hhead; exact Hhead).
  assert (Hew' : g_err g = 0 \/ g_again g <> 0) by exact Hew.
  eapply evt_mono.
  { eapply (sp_wcall RT AF A).
    all: first [exact Hnz | exact HA8 | exact HAh | exact Hag31 | exact Hagp | exact HART1 | exact INA | exact Hhead0
               | exact Hmi1 | exact Hew' | (clear - Herr; unfold in_int in Herr; lia)]. }
  intros ms (a3' & a4' & a5' & ->).
  exists m1, junk, a3', a4', a5'. split; [reflexivity|].
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact Hfr0|]. split; [exact Hf1|]. split; [exact HART1|]. split; [exact Hmi1|].
  split; [exact Hstk1| exact FR].
Qed.

Lemma sp_api_setlsA : forall (g : G) lv st, api_ok (Some g) -> api_ok (Some (set_strategy st (set_level lv g))).
Proof using. intros g lv st H g' E. injection E as <-. destruct g. exact (H _ eq_refl). Qed.

Lemma sp_wok_setlsA : forall (g gh : G) lv st, w_okA g gh -> w_okA g (set_strategy st (set_level lv gh)).
Proof using.
  intros g gh lv st (Hapi & H1). split; [exact (sp_api_setlsA gh lv st Hapi)|]. destruct gh. exact H1.
Qed.

Lemma sp_ok_setlsA : forall (g : G) lv st, gz_ok g -> in_int lv -> in_int st ->
  gz_ok (set_strategy st (set_level lv g)).
Proof using. intros g lv st H Hl Hs. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** deflateParams' [dhome] from the handle's allocations: the blocks are [z_allocs], and the stream lies in the
    state block (the head entry), which no block equals by [gz_fp]'s disjointness. *)
Lemma sp_dhome : forall (g : G) (d : DS), s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> addr (g_self g) mod 8 = 0 ->
  dhome addr dblocks (owned (Some g)) (addr (g_self g) + GZ_OFF_STRM) d.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hfk_dp cfk_of Hfkc Hlvz Hfkz lv_of fk_of.
  intros g d Ez Hd H8. unfold dhome. cbn [GzContracts.owned]. split.
  - intros x Hx. unfold gz_allocs, gz_owned, z_allocs. rewrite Ez.
    right. apply in_or_app. right. right. apply in_or_app. right. exact Hx.
  - exists (g_self g), GZ_STATE_SIZE. split; [left; reflexivity|]. split.
    + intros Hin. apply in_map_iff in Hin as ([p n] & E & Hpn). cbn [fst snd] in E. injection E as E1 E2.
      unfold gz_fp, gz_allocs, fp_of in Hd. cbn [ivs_disjoint map] in Hd. destruct Hd as [HF _].
      rewrite Forall_forall in HF.
      assert (IN : In (addr p, addr p + n) (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))
                                                  (gz_owned dblocks iblocks g))).
      { apply in_map_iff. exists (p, n). split; [reflexivity|]. unfold gz_owned, z_allocs. rewrite Ez.
        apply in_or_app. right. right. apply in_or_app. right. exact Hpn. }
      specialize (HF _ IN). cbn [fst snd] in HF. rewrite E1, E2 in HF. unfold GZ_STATE_SIZE in HF. lia.
    + unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_SIZE. split; [lia|]. split; [lia|]. split; [exact H8|].
      split; [reflexivity|]. rewrite Zplus_mod, H8. reflexivity.
Qed.

(** errno's cell across a call with no client writes (Main's copy of [sp_errno_frame]). *)
Lemma sp_errno_frameM : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hfk_e Hfk_dp Hfkc Hfkz Hlvz.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

(** The end from 0x8adf8 with handle [gh] at memory [mm]: level and strategy stored ([head_storeA] for
    [set_strategy st (set_level lv gh)]), 0, the epilogue. *)
Lemma sp_fin_exit : forall (g gh : G) (lv st : Z) (s st0 : St) (m mm : mem) (c : Cl) (lo : Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x4 x6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned (Some g)) sp tp lo ->
  env_A addr env cl_live cl_frames RT Σ' c st0 mm (owned (Some gh)) (wz (bv_unsigned sp + -80)) tp lo ->
  frame c s st0 m mm sp ERRNO_IV ->
  GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks st0 mm (addr (g_self g)) (Some gh) ->
  ART RT Σ' mm -> mem_inv bsegs mm -> stk bsegs mm lo (bv_unsigned sp + -80) -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  rw_cells bsegs mm (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7) -> errno_cellA mm ->
  g_mode gh = GZ_WRITE -> g_direct gh = 0 -> addr (g_self gh) = addr (g_self g) ->
  in_int lv -> in_int st -> frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  gz_step (Some g) (Some (set_strategy st (set_level lv gh))) 0 -> api_ok (Some (set_strategy st (set_level lv gh))) ->
  sz_keep (Some g) (Some (set_strategy st (set_level lv gh))) ->
  evt bsegs (spost Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some (set_strategy st (set_level lv gh)), Z_OK) st0)
    (MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120)) (wz st) x0
             (wz (addr (g_self g))) a2 a3 a4 a5 a6 a7 (wz lv) (wz (addr (g_self g) + 96)) (wz (addr (g_self g)))
             (wz 2147450880) (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880))
             (wz ((addr (g_self g) + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x9b354) fc None mm (seg_rom bsegs)).
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hfk_dp cfk_of Hfkc Hlvz Hfkz Halign lv_of fk_of AF Hzri Hzrd Hlaws client.
  intros g gh lv st s st0 m mm c lo Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r0 t0 t1 t2 x0 x1 a1 a2 a3 a4
         a5 a6 a7 x4 x6 t3 t4 t5 t6 F fc junk Henv0 Henv1 Hfr1 Hf1 HART1 Hmi1 Hstk1 LOW1 FR Herrno1 Hmw Hdir0 Eself Hlv
         Hst Hfc Hlo Hsp63 Hstep Hapi' Hszk.
  pose proof Henv1 as (Henv1' & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk1 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof Hf1 as Hf1'. destruct Hf1' as [[Hfile Hrel1] Hok]. destruct (Hok gh eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  set (A := addr (g_self g)) in *.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. pose proof (Hlive _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself in X. exact X. }
  pose proof (Halign _ _ _ _ _ _ _ Henv1') as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself in HA8.
  pose proof (af_live_range RT AF Σ' mm _ _ HART1 INA) as (_ & HAe & _).
  pose proof (af_sp0_range RT AF Σ' mm HART1) as SP0R.
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  assert (HAlo : A + 248 <= lo).
  { clear - HAe LOW1. lia. }
  destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite <- Eself in Hzs, Hz.
  assert (Hhead0 : rw_cells bsegs mm A
            (gz_head (x_have (g_x gh)) nxt (x_pos (g_x gh)) GZ_WRITE (g_fd gh) (addr (fst (g_path gh))) (g_size gh)
               (g_want gh) inp outp 0 how start eof past (g_level gh) (g_strategy gh) rst skip (g_seek gh) (g_err gh)
               (msg_addr addr gh) (pad0_14 gh pad0) pad1))
    by (rewrite <- Hmw; rewrite Hdir0 in Hhead; exact Hhead).
  eapply evt_cut.
  { eapply (sp_wfin RT AF A).
    all: first [exact Hnz | exact HA8 | exact HAh | exact HART1 | exact INA | exact Hhead0 | exact Hmi1
               | (clear - Hlv; unfold in_int in Hlv; lia) | (clear - Hst; unfold in_int in Hst; lia)
               | (rewrite <- Eself; exact Hnz)]. }
  intros ms (a1' & m2 & -> & HH2 & MU2 & WM2 & MI2).
  assert (HH2' : rw_cells bsegs m2 (addr (g_self gh))
            (gz_head (x_have (g_x gh)) nxt (x_pos (g_x gh)) (g_mode gh) (g_fd gh) (addr (fst (g_path gh)))
               (g_size gh) (g_want gh) inp outp (g_direct gh) how start eof past lv st rst skip (g_seek gh)
               (g_err gh) (msg_addr addr gh) (pad0_14 gh pad0) pad1))
    by (rewrite Eself, Hmw, Hdir0; exact HH2).
  rewrite <- Eself in MU2, HAlo, INA.
  destruct (head_storeA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames Hlaws
              (zrd_frame_of_keep addr zrd dblocks Hzrd) (zri_frame_of_keep addr zri iblocks Hzri) RT AF Σ' c st0 mm mm
              m2 gh (set_strategy st (set_level lv gh)) (wz (bv_unsigned sp + -80)) tp lo nxt inp outp start skip ni no
              ti to how eof past rst ao pad0 pad1 p1 p2 (Lrefl c st0 mm (wz (bv_unsigned sp + -80)) [])
              (wmono_refl bsegs mm) Henv1' Htp Hlive Hcl Hcf Hbd HART1 ltac:(rewrite Esp; exact Hstk1)
              ltac:(clear - HAlo; lia) INA Hzs Hfields Hmem Hz Hdisj Hrng MU2 WM2 MI2 HH2' Hfields eq_refl eq_refl
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (sp_ok_setlsA gh lv st Hgok Hlv Hst) ltac:(rewrite Eself; exact Hnz) ltac:(rewrite Eself; exact Hhi))
    as (Henv2 & Hfr2 & Hgzf2 & Hafter2).
  destruct Hafter2 as (HART2 & Hmi2 & _ & Hstk2). rewrite Esp in Hstk2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7)).
  { eapply (rw_cells_transport bsegs _ mm m2); [exact FR| exact MU2| exact WM2|].
    unfold sp_frame. cbn [cells_size csize Nat.add disjoint_from]. clear - HAlo Hlo. split; [lia| exact I]. }
  pose proof Henv2 as (Henv2' & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  eapply (sp_exit addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames Hlaws RT
            (Some g) A (Some (set_strategy st (set_level lv gh)), Z_OK) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
            s11 c s st0 m m2 lo).
  all: first [exact Henv0 | exact Henv2' | exact Htp | exact Hlive2 | exact Hcl2 | exact Hcf2 | exact Hbd2
             | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr2 ltac:(rewrite Esp; lia)
                                                    ltac:(intros xq Hxq; first [exact I | exact Hxq | (cbn [outside] in *; tauto)])))
             | exact FR2 | exact HART2 | exact Hmi2 | exact Hstk2 | exact Hszk | exact Hfc | lia | exact Hsp63 | idtac].
  all: first [exact (sp_errno_frameM _ _ _ _ _ _ Hfr2 Herrno1)
             | (unfold GzContracts.res_api, GzContracts.res_file; cbn [fst snd];
                split; [split; [rewrite gzw_wz; reflexivity| rewrite <- Eself; exact Hgzf2]|];
                split; [unfold Z_OK; lia|]; split; [exact Hstep| exact Hapi']) | idtac].
Qed.

(** gzsetparams in its frame at [pc] (the state block at [addr (g_self g)] in a0, the strategy in s2, the level in
    s3, the shadow base in s5, the level's shadow in s7), with handle [gh] at runtime state [Σ1]: 0x8addc
    (deflateParams' call) and 0x8adf8 (the stores). *)
Definition sp_at (g gh : G) (lv st : Z) (s s1 : St) (m : mem) (c : Cl) (lo : Z) (Σ1 : rts RT)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (pc : Z) (ms : machine_state) : Prop :=
  exists (m1 : mem) (junk : list byte) (r0 t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120)) (wz st) a0
               (wz (addr (g_self g))) a2 a3 a4 a5 a6 a7 (wz lv) (wz (addr (g_self g) + 96)) (wz (addr (g_self g)))
               (wz 2147450880) (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880))
               (wz ((addr (g_self g) + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1
               (seg_rom bsegs)
    /\ frm0 fc
    /\ env_A addr env cl_live cl_frames RT Σ1 c s1 m1 (owned (Some gh)) (wz (bv_unsigned sp + -80)) tp lo
    /\ frame c s s1 m m1 sp ERRNO_IV
    /\ GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s1 m1 (addr (g_self g)) (Some gh)
    /\ ART RT Σ1 m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1r s2 s3 s4 s5 s6 s7)
    /\ w_okA g gh /\ g_direct gh = 0 /\ gz_skp gh = 0 /\ addr (g_self gh) = addr (g_self g)
    /\ sz_keep (Some g) (Some gh) /\ errno_cellA m1.

(** The runtime state [Σ1] against the entry's [Σ]: [extra] is the credit still held beyond the handle's
    potential (deflateParams' [KP] before its call). *)
Definition sp_acct (g gh : G) (Σ Σ1 : rts RT) (extra : Z) : Prop :=
  rt_frames RT Σ1 = rt_frames RT Σ
  /\ rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + KP + cr_of FGz_error) + gz_Phi C KC phi gh + extra
     <= rt_credit RT Σ1
  /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of FGzsetparams)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (owned (Some gh)).

(** The buffers part's end: 0, at 0x8adf8 with its handle. *)
Definition sp_Q1 (g : G) (lv st : Z) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (r : G * Z) (s' : St) (cf' : config) : Prop :=
  snd r = 0
  /\ exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (sp_at g (fst r) lv st s s' m c lo Σ' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0x9b354) cf'
       /\ sp_acct g (fst r) Σ Σ' 0.

Lemma sp_in_advance0A : forall (g : G), in_advance 0 g = g.
Proof using.
  intros g.
  destruct g as [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset skip
                 seek err msg [src ain nout aout z]].
  unfold in_advance, set_ain, set_src, set_strm. cbn. destruct src; rewrite ?Z.add_0_r, Z.sub_0_r; reflexivity.
Qed.

Lemma sp_Phi_d : forall (g : G) d, s_ain (g_strm g) = 0 -> gz_skp g = 0 -> s_z (g_strm g) = ZDef d ->
  gz_Phi C KC phi g = C * phi d.
Proof using.
  intros g d Ea Es Ez. unfold gz_Phi, gz_pot, gz_pend, gz_ind, gz_phi. rewrite Ea, Es, Ez. cbn. ring.
Qed.

Lemma sp_implMA_let : forall {A B : Type} (a : A) (k : A -> @M St B) s Q cf,
  implMA bsegs node nstep obsF (mbind (gret gops a) k) s Q cf -> implMA bsegs node nstep obsF (k a) s Q cf.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e gret_mret. intros A B a k s Q cf H. rewrite gret_mret in H. exact H. Qed.

(** deflateParams (0x8addc, the buffers set, no input pending): the call by [dparams_cspecA] (dhome by
    [sp_dhome]), the handle with the stream's new state and its output ([rel_deflA]), mv a0,s0, at 0x8adf8. *)
Lemma sp_dpA : forall (g ga : G) (lv st : Z) (s s1 : St) (m : mem) (c : Cl) (lo : Z) (Σ Σ1 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ms : machine_state),
  in_int lv -> in_int st ->
  lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzsetparams <= FRAMES_MAX)%nat ->
  cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + KP + cr_of FGz_error <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzsetparams) <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc -> g_size ga <> 0 -> s_ain (g_strm ga) = 0 ->
  sp_at g ga lv st s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0x9b340 ms ->
  sp_acct g ga Σ Σ1 KP ->
  ASTA RT Σ1 (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF
    (match s_z (g_strm ga) with
     | ZDef d => let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) lv st in
                 gret gops (out_put outb (set_z (ZDef d') ga), 0)
     | _ => gunr gops
     end) s1 (sp_Q1 g lv st s m c lo Σ ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hdparams Hfk_dp Hstk_dp Hcpc_dp cfk_of cstack_of cpc_of Hfkc Hlvz Hfkz Hzrd_weak Halign Hnobs Hstk_rt gunr_munr gret_mret AF Hlaws client.
  intros g ga lv st s s1 m c lo Σ Σ1 PMc mo0 cf ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
         Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hfd HM Hsz Ea0 Hat Hacct HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst0 & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst0 as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  destruct Hat as (m1 & junk & r0 & t0 & t1 & t2 & a0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5
                   & t6 & F & fc & -> & Hfc & Henv1 & Hfr1 & Hf1 & HART1 & Hmi1 & Hstk1 & FR1 & Hw1 & Hda & Hska
                   & Eself & Hszk1 & Herrno1).
  destruct Hacct as (Efr1 & Hcr1 & Esp01 & Evsh1 & Hlv1 & Hlk1).
  destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [rewrite gunr_munr; apply implMA_unr| |rewrite gunr_munr; apply implMA_unr].
  pose proof Henv1 as (Henv1' & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1).
  pose proof Hw1 as (Hapi1 & Emd1 & Hmw & Efd1 & Hused1 & Hxp1).
  destruct (Hapi1 ga eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmwa : g_mode ga = GZ_WRITE) by (rewrite Emd1; exact Hmw).
  destruct (Hwa1 Hmwa) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1].
  destruct (Hok1 ga eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hcl : comp_live ga) by (split; [exact Hsz| split; [exact Hmwa | exact Hda]]).
  destruct (Hout1 Hcl) as (Hxn & Hao0 & Hnao).
  rewrite <- Eself in Hrel1, HA.
  pose proof Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                       & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (Hfi & Hfo & _ & _ & _ & _ & _ & Hfcl & _).
  destruct (Hfi Hsz) as (pi & Epi & Einp).
  assert (Hol : out_live ga) by (split; [exact Hsz | right; exact Hda]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  destruct (Hfcl Hcl) as (Eno & Eao).
  pose proof Hz as Hz0. unfold gz_zstate in Hz0. rewrite Ez in Hz0. destruct Hz0 as (ZR & Eti & Eto).
  assert (Hlen : zlen (b_data (g_out ga)) = g_size ga).
  { rewrite (Houtlen Hol). rewrite Hmwa. cbn. lia. }
  set (w := lsub (b_data (g_out ga)) (s_nout (g_strm ga)) (s_aout (g_strm ga))).
  assert (Hwl : zlen w = s_aout (g_strm ga)).
  { unfold w, lsub, zlen. rewrite length_firstn, length_skipn. unfold zlen in Hlen. lia. }
  assert (Eno' : no = addr po + s_nout (g_strm ga)) by (rewrite Eno, Eoutp; reflexivity).
  assert (Enw : no + zlen w = addr po + g_size ga) by (rewrite Eno', Hwl; lia).
  (* the call's premises *)
  pose proof (zkeep_disjA addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (g_size ga) Hsz Epi Epo Ez Hdisj
                ltac:(lia) ltac:(lia) ltac:(lia)) as HKx. cbv zeta in HKx.
  pose proof (owned_in_liveA addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (g_size ga) Hsz Epi Epo Ez
                ltac:(lia) ltac:(lia) ltac:(lia)) as HOw.
  pose proof (win_apartA addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (s_aout (g_strm ga)) Hsz Epi Epo Ez Hdisj
                ltac:(lia) ltac:(lia) ltac:(lia)) as HWin.
  pose proof (zkeep_ownedA addr dblocks iblocks ga pi po (s_nout (g_strm ga)) Hsz Epi Epo ltac:(lia)) as HKo.
  rewrite <- Enw, <- Eno' in HKx, HOw. rewrite <- Hwl, <- Eno' in HWin.
  rewrite <- Einp, <- Eoutp in HKx, HKo.
  pose proof (Halign _ _ _ _ _ _ _ Henv1') as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (sp_dhome ga d Ez Hdisj HA8) as HDh.
  (* io_in: deflateParams takes next_in as a pointer value; the stream cell holds wz ni, which is wz (ni mod 2^64) *)
  assert (EW : wz (ni mod 2 ^ 64) = wz ni).
  { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
    apply Z.mod_mod. apply Z.pow_nonzero; lia. }
  pose proof (Hdparams (owned (Some ga)) (addr (g_self ga) + GZ_OFF_STRM) (ni mod 2 ^ 64) no lv st d (gz_live ga) w p1 p2
                (zkeepA addr ga inp outp (s_nout (g_strm ga))) Hlv Hst
                ltac:(pose proof (Z.mod_pos_bound ni (2 ^ 64) ltac:(lia)); lia) ltac:(rewrite Hwl; lia) HKx HOw HDh HWin)
    as DP.
  (* the window's bytes, from out's *)
  assert (Hw8 : u8arr bsegs m1 no (gz_bytes w)).
  { pose proof Hmem as (_ & Hou & _). pose proof (Hou Hol) as Ho.
    rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm ga))) (b_data (g_out ga))), gzbytes_appA in Ho.
    apply u8arr_appA in Ho. destruct Ho as [_ Ho2].
    unfold gz_bytes at 1 in Ho2. rewrite length_map, length_firstn in Ho2.
    replace (outp + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm ga))) (length (b_data (g_out ga))))) with no in Ho2
      by (unfold zlen in *; lia).
    unfold w. rewrite (lsub_tailA _ _ (s_aout (g_strm ga))) by (unfold zlen in *; lia). exact Ho2. }
  rewrite Hwl in DP.
  pose proof (sp_Phi_d ga d Ea0 Hska Ez) as EPa.
  (* to deflateParams' entry *)
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ cf HM HA).
  { intros ms0 <-. eapply sp_wtodp. all: exact (wz 0). }
  intros ms' c' <- HA'.
  rewrite <- (gzw_wz lv), <- (gzw_wz st) in HA'.
  apply (sp_implMA_let (gd_params gops d (s_aout (g_strm ga)) lv st)
           (fun r => let '(d', outb, _) := r in gret gops (out_put outb (set_z (ZDef d') ga), 0))).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact DP.
  - exact Henv1.
  - cbv beta. rewrite Ea0, Eti, Eto, Eao in Hzs.
    split; [unfold zs_head in Hzs |- *; rewrite EW; exact Hzs|]. split; [exact ZR|]. split; [exact Hw8|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply kx_off_ownedA. exact HKo.
  - constructor.
  - rewrite Esp. lia.
  - rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 HM).
  - exact HART1.
  - split; [rewrite Esp; exact Hstk1|]. split; [rewrite Esp01; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - rewrite Esp, (rt_ceil_vsh RT Σ Σ1 Evsh1). lia.
  - rewrite Efr1. lia.
  - rewrite EPa in Hcr1. lia.
  - lia.
  - rewrite Hcpc_dp. exact HA'.
  - intros [[d' outb] rc] s' cf' (Σ' & HA2 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk').
    cbv beta iota in Hcr', Hlk' |- *.
    rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
             (fun ms3 => sp_at g (out_put outb (set_z (ZDef d') ga)) lv st s s' m c lo Σ' ra sp gp tp s0 s1r s2 s3 s4
                           s5 s6 s7 s8 s9 s10 s11 0x9b354 ms3
                         /\ owned (Some (out_put outb (set_z (ZDef d') ga))) = owned (Some ga))
             cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
    + intros ms2 [Hpost Haft].
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR).
      destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
      cbv beta iota in HR.
      destruct HR as (He0 & Hrc & Hob & Hdbl & (p1' & p2' & Hzs2) & Hw2 & (b' & ZR2' & Hbb)).
      unfold zs_head in Hzs2. rewrite EW in Hzs2.
      assert (ZR2 : zrd (gz_live ga) m2 (addr (g_self ga) + GZ_OFF_STRM) d').
      { destruct (gz_live ga) eqn:El.
        - rewrite (Hbb eq_refl) in ZR2'. exact ZR2'.
        - destruct b'; [exact (Hzrd_weak _ _ _ ZR2') | exact ZR2']. }
      replace (ret_pc (wz 0x9b350)) with (wz 0x9b350) by (apply bv_eq; vm_compute; reflexivity).
      rewrite !gzw_wz.
      assert (Hlen2 : zlen (lput (b_data (g_out ga)) (s_nout (g_strm ga)) outb) = zlen (b_data (g_out ga)))
        by (apply lput_lenA; lia).
      assert (Eown : owned (Some (out_put outb (set_z (ZDef d') ga))) = owned (Some ga)).
      { rewrite <- (sp_in_advance0A (set_z (ZDef d') ga)).
        exact (owned_deflA dblocks iblocks ga d d' 0 outb Ez Hdbl Hlen2). }
      assert (Hrel' : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self ga))
                        (out_put outb (set_z (ZDef d') ga))).
      { rewrite <- (sp_in_advance0A (set_z (ZDef d') ga)).
        eapply (rel_deflA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m1 m2 ga d d' 0 outb pi po nxt inp
                  outp start skip ni no how eof past rst ao pad0 pad1 p1' p2');
          [exact Hcl | exact Hout1 | exact Epi | exact Epo | exact Ez | exact Hhead | exact Hfields | exact Hmem
          | exact Hdisj | exact Hrng | exact Hlen | exact Hk2 | | | exact Hob | exact Hdbl | | exact ZR2 | exact Hw2].
        - intros bs off _ Ha. exfalso. exact (Ha Ea0).
        - rewrite Ea0. lia.
        - rewrite Ea0. replace (ni + 0) with ni by lia. replace (0 - 0) with 0 by lia. exact Hzs2. }
      assert (Hok' : gz_ok (out_put outb (set_z (ZDef d') ga))).
      { rewrite <- (sp_in_advance0A (set_z (ZDef d') ga)).
        apply gz_ok_deflA; [exact Hgok1 | exact Hout1 | exact Hcl | exact Hlen | rewrite Ea0; lia | exact Hob]. }
      assert (Hout' : out_ok (out_put outb (set_z (ZDef d') ga))).
      { rewrite <- (sp_in_advance0A (set_z (ZDef d') ga)).
        apply out_ok_deflA; [exact Hout1 | exact Hcl | exact Hob]. }
      assert (Hw' : w_okA g (out_put outb (set_z (ZDef d') ga))).
      { eapply (w_ok_backA g ga); [exact Hw1 | | exact Hmsg1 | exact Hout' | | exact Hused1 | apply Z.le_refl | ].
        - unfold fresh_ok. split; [intros E; exfalso; exact (Hsz E) | intros E; exfalso; exact (E Hda)].
        - unfold w_back. split; [reflexivity|]. split; [reflexivity|].
          split; [intros Hq1 Hq2; exact (conj Hq1 Hq2)|]. split; intros Hq; exact Hq.
        - intros _ Ha. exfalso. exact (Ha Ea0). }
      assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1r s2 s3 s4 s5 s6 s7)).
      { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros y1 Hy1. eapply Labove; [exact Hfr2| rewrite Esp; lia| exact I]. }
      assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
      { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr2 ltac:(rewrite Esp; lia) ltac:(intros xq Hxq; first [exact I | exact Hxq | (cbn [outside] in *; tauto)]))). }
      (* mv a0,s0 *)
      zstep.
      apply evt_done. split; [| exact Eown].
      unfold sp_at. rewrite <- Eself.
      do 19 eexists. split; [reflexivity|].
      split; [exact Hfc2|]. split; [rewrite Eown; exact Henv2|]. split; [exact Hfr12|].
      split.
      { split; [split; [first [reflexivity | exact Hfile1] | exact Hrel']|].
        intros g4 E. injection E as <-.
        split; [exact Hok' | split; [first [exact Hnz1 | (rewrite Eself; exact Hnz1)]
                                    | first [exact Hhi1 | (rewrite Eself; exact Hhi1)]]]. }
      split; [exact HART2|]. split; [exact Hmi2|]. split; [exact Hstk2|]. split; [exact FR2|].
      split; [exact Hw'|]. split; [exact Hda|]. split; [exact Hska|]. split; [reflexivity|].
      split; [| exact (sp_errno_frameM _ _ _ _ _ _ Hfr2 Herrno1)].
      apply (sz_keep_trans _ _ _ Hszk1).
      apply sz_keep_of; [reflexivity | intros _; reflexivity | intros E; exfalso; exact (Hsz E) | apply Z.le_refl].
    + intros c'' Hc''. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' Hc'') as [HA3 _].
      destruct (asta_eq RT Σ' _ _ c'' HA3) as (ms3 & [_ Eown] & _).
      unfold sp_Q1, sp_acct. cbn [fst snd].
      split; [reflexivity|]. exists Σ'. split; [exact (asta_mono RT Σ' _ _ _ c'' HA3 (fun ms Hm => proj1 Hm))|].
      split; [rewrite Hfr'; exact Efr1|].
      split.
      { rewrite (sp_Phi_d (out_put outb (set_z (ZDef d') ga)) d' Ea0 Hska eq_refl). rewrite EPa in Hcr1. lia. }
      split; [congruence|]. split; [congruence|]. split; [lia|].
      rewrite Eown. exact (live_keep_trans _ _ _ _ _ _ _ Hlk1 Hlk').
Qed.

(** From the buffers part's end (0, at 0x8adf8): level and strategy stored, Z_OK ([sp_fin_exit]). *)
Lemma sp_outer : forall (g : G) (lv st : Z) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (r : G * Z) (s' : St) (cf' : config),
  env c s m (owned (Some g)) sp tp lo -> in_int lv -> in_int st -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzsetparams ->
  sp_Q1 g lv st s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' cf' ->
  implMA bsegs node nstep obsF
    (let '(g2, r2) := r in
     if r2 =? -1 then gret gops (Some g2, g_err g2)
     else gret gops (Some (set_strategy st (set_level lv g2)), Z_OK)) s'
    (fun r0 s0' cf0 => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True) (spost Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g)
                                     (addr (g_self g)) r0 s0') cf0
       /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + KP + cr_of FGz_error) + cr_backo C KC phi (fst r0)
          <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzsetparams)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (fst r0))) cf'.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hfk_dp cfk_of Hfkc Hlvz Hfkz Halign fk_of Hstk_rt gret_mret AF Hzri Hzrd Hlaws client.
  intros g lv st s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 [g2 r2] s' cf' Henv0 Hlv Hst Hcall Hlo
         (Er2 & Σ' & HA2 & Hacct).
  cbn [snd fst] in Er2, HA2, Hacct |- *. subst r2. change (0 =? -1) with false. cbv iota.
  pose proof Hcall as (Hst0 & Hsp0 & Hrt & Htop & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  destruct Hacct as (Efr & Hcr & Esp0 & Evsh & Hlv' & Hlk).
  (* the handle is still writing (fix (B): the refund is cr_back only then) *)
  assert (Hmw2 : g_mode g2 = GZ_WRITE).
  { destruct (asta_eq RT Σ' _ _ cf' HA2) as (ms2 & Hat2 & _).
    destruct Hat2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
                      & ? & ? & ? & ? & ? & ? & ? & ? & ? & (? & Emd & Hmw & ?) & ?).
    rewrite Emd; exact Hmw. }
  rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
           (spost Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
              (Some (set_strategy st (set_level lv g2)), Z_OK) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
  - intros ms (m1 & junk & r0 & t0 & t1 & t2 & a0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
               & F & fc & -> & Hfc & Henv1 & Hfr1 & Hf1 & HART1 & Hmi1 & Hstk1 & FR1 & Hw1 & Hda & Hska & Eself & Hszk1 & Herrno1).
    pose proof Hw1 as (_ & Emd & Hmw & _).
    pose proof (sp_wok_setlsA g g2 lv st Hw1) as Hw'.
    eapply (sp_fin_exit g g2 lv st s s' m m1 c lo Σ').
    all: first [exact Henv0 | exact Henv1 | exact Hfr1 | exact Hf1 | exact HART1 | exact Hmi1 | exact Hstk1 | exact FR1 | exact Herrno1
               | (rewrite Emd; exact Hmw) | exact Hda | exact Eself | exact Hlv | exact Hst | exact Hfc
               | exact (w_ok_stepA g _ Hw') | exact (proj1 Hw')
               | (apply (sz_keep_trans _ _ _ Hszk1); apply sz_keep_of;
                  [reflexivity | intros _; reflexivity | intros E; left; exact E | apply Z.le_refl])
               | (rewrite Esp0; exact Hsp0)
               | (clear - Hlo Hstk_rt; unfold RT_STACK in *; lia) | exact Hsp63 | idtac]. all: exact (wz 0).
  - intros c'' Hc''. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' Hc'') as [HA3 _].
    exists Σ'. split; [exact HA3|]. split; [exact Efr|].
    split.
    { cbn [fst]. erewrite cr_backo_write by (destruct g2; exact Hmw2). unfold cr_back.
      replace (gz_Phi C KC phi (set_strategy st (set_level lv g2))) with (gz_Phi C KC phi g2)
        by (destruct g2; reflexivity).
      lia. }
    split; [exact Esp0| split; [exact Evsh| split; [exact Hlv'|]]].
    cbn [fst]. replace (owned (Some (set_strategy st (set_level lv g2)))) with (owned (Some g2))
      by (destruct g2; reflexivity).
    exact Hlk.
Qed.

(** gzsetparams at the size test (0x8ad80): the state block in a0, the level in a1, the strategy in a2, the shadow
    base in s5, the level's shadow in s7; the rest as [sp_at]. *)
Definition sp_at80 (g gh : G) (lv st : Z) (s s1 : St) (m : mem) (c : Cl) (lo : Z) (Σ1 : rts RT)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms : machine_state) : Prop :=
  exists (m1 : mem) (junk : list byte) (r0 t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120)) (wz st) a0
               (wz (addr (g_self g))) a2 a3 a4 a5 a6 a7 (wz lv) (wz (addr (g_self g) + 96)) (wz (addr (g_self g)))
               (wz 2147450880) (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880))
               (wz ((addr (g_self g) + 96) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x9b2f0) fc None m1
               (seg_rom bsegs)
    /\ frm0 fc
    /\ env_A addr env cl_live cl_frames RT Σ1 c s1 m1 (owned (Some gh)) (wz (bv_unsigned sp + -80)) tp lo
    /\ frame c s s1 m m1 sp ERRNO_IV
    /\ GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s1 m1 (addr (g_self g)) (Some gh)
    /\ ART RT Σ1 m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1r s2 s3 s4 s5 s6 s7)
    /\ w_okA g gh /\ g_direct gh = 0 /\ gz_skp gh = 0 /\ addr (g_self gh) = addr (g_self g)
    /\ sz_keep (Some g) (Some gh) /\ errno_cellA m1.

(** The buffers part (0x8ad80, the buffers set): gz_comp(state, Z_BLOCK) if input is pending ([gz_comp_stmt2A]: it
    cannot fail then), then deflateParams ([sp_dpA]). *)
Lemma sp_inner : forall (g g1 : G) (lv st : Z) (s s1 : St) (m : mem) (c : Cl) (lo : Z) (Σ Σ1 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ms : machine_state),
  in_int lv -> in_int st ->
  lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzsetparams <= FRAMES_MAX)%nat ->
  cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + KP + cr_of FGz_error <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzsetparams) <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc -> wr_ok s (g_fd g) -> g_size g1 <> 0 ->
  sp_at80 g g1 lv st s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  sp_acct g g1 Σ Σ1 KP ->
  ASTA RT Σ1 (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF
    (mbind (if negb (s_ain (g_strm g1) =? 0) then gz_comp gops gfuel g1 Z_BLOCK else gret gops (g1, 0))
       (fun x => let '(ga, ra0) := x in
          if ra0 =? -1 then gret gops (ga, -1)
          else match s_z (g_strm ga) with
               | ZDef d => let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) lv st in
                           gret gops (out_put outb (set_z (ZDef d') ga), 0)
               | _ => gunr gops
               end))
    s1 (sp_Q1 g lv st s m c lo Σ ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hdparams Hfk_dp Hstk_dp Hcpc_dp cfk_of cstack_of cpc_of Hcomp2 Hfkc Hstk_c Hpcc Hlvz Hfkz Hzrd_weak Hwr_frame Halign HKP Hnobs Hstk_rt pc_of gunr_munr gret_mret AF Hlaws client.
  intros g g1 lv st s s1 m c lo Σ Σ1 PMc mo0 cf ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
         Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hfd HM Hwok Hsz Hat Hacct HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst0 & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst0 as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  pose proof Hat as (m1 & junk & r0 & t0 & t1 & t2 & a0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4
                     & t5 & t6 & F & fc & Ems & Hfc & Henv1 & Hfr1 & Hf1 & HART1 & Hmi1 & Hstk1 & FR1 & Hw1 & Hda & Hska
                     & Eself & Hszk1 & Herrno1).
  subst ms.
  pose proof Hacct as (Efr1 & Hcr1 & Esp01 & Evsh1 & Hlv1 & Hlk1).
  pose proof Henv1 as (Henv1' & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1).
  pose proof Hw1 as (Hapi1 & Emd1 & Hmw & Efd1 & Hused1 & Hxp1).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1].
  destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hsz31 : 0 < g_size g1 < 2 ^ 31) by (unfold in_int in *; lia).
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite Eself in X. exact X. }
  pose proof (Halign _ _ _ _ _ _ _ Henv1') as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  rewrite Eself in HA8.
  pose proof (af_live_range RT AF Σ1 m1 _ _ HART1 INA) as (_ & HAe & _).
  pose proof (af_sp0_range RT AF Σ1 m1 HART1) as SP0R.
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  pose proof Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                       & p1 & p2 & Hhead & Hzs & _).
  assert (Hhead0 : rw_cells bsegs m1 (addr (g_self g))
            (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) GZ_WRITE (g_fd g1) (addr (fst (g_path g1))) (g_size g1)
               (g_want g1) inp outp 0 how start eof past (g_level g1) (g_strategy g1) rst skip (g_seek g1) (g_err g1)
               (msg_addr addr g1) (pad0_14 g1 pad0) pad1))
    by (rewrite <- Hmw1; rewrite Hda in Hhead; exact Hhead).
  destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea0|Ea0].
  - (* no input pending: deflateParams *)
    replace (negb (s_ain (g_strm g1) =? 0)) with false by (rewrite Ea0; reflexivity). cbv iota.
    rewrite gret_mret. apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    rewrite Ea0 in Hzs.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _
              (sp_at g g1 lv st s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0x9b340) cf HM HA).
    + intros ms0 <-.
      eapply evt_mono.
      * eapply (sp_wain0 RT AF (addr (g_self g))).
        all: first [exact Hnz1 | exact HA8 | exact HAh | exact HART1 | exact INA | exact Hhead0 | exact Hzs
                   | exact Hmi1 | exact Hsz31].
      * intros ms1 (a1' & a2' & ->). unfold sp_at. do 19 eexists. split; [reflexivity|].
        split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|]. split; [exact Hf1|].
        split; [exact HART1|]. split; [exact Hmi1|]. split; [exact Hstk1|]. split; [exact FR1|].
        split; [exact Hw1|]. split; [exact Hda|]. split; [exact Hska|]. split; [exact Eself|]. split; [exact Hszk1| exact Herrno1].
    + intros ms' c' Hat' HA'.
      exact (sp_dpA g g1 lv st s s1 m c lo Σ Σ1 PMc mo0 c' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms'
               Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hfd HM Hsz Ea0 Hat' Hacct HA').
  - (* input pending: gz_comp(state, Z_BLOCK) first *)
    replace (negb (s_ain (g_strm g1) =? 0)) with true
      by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Ea0).
    cbv iota.
    assert (Hai31 : 0 < s_ain (g_strm g1) < 2 ^ 31) by (unfold in_int in *; lia).
    pose proof (Hcomp2 g1 (addr (g_self g)) Z_BLOCK 0) as HCo. rewrite Hpcc in HCo.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ cf HM HA).
    { intros ms0 <-.
      eapply (sp_wtocomp RT AF (addr (g_self g))).
      all: first [exact Hnz1 | exact HA8 | exact HAh | exact HART1 | exact INA | exact Hhead0 | exact Hzs
                 | exact Hmi1 | exact Hsz31 | exact Hai31]. }
    intros ms' c' (a2' & ->) HA'.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HCo; [unfold Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | lia | exact Hsz].
    + exact Henv1.
    + split; [split; [exact Hf1| reflexivity]|]. split; [reflexivity|].
      split; [rewrite Efd1; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwok)|].
      split.
      * intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
      * split; [intros bs off Eu Ha; destruct (Hsrc1 Ha) as [off' Eo]; rewrite Eo in Eu; discriminate| exact Herrno1].
    + cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
      constructor; [| constructor]. intros Hn. exfalso.
      destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfd).
    + exact (pin_mat_stable PMc mo0 HM).
    + exact HART1.
    + split; [rewrite Esp; exact Hstk1|]. split; [rewrite Esp01; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σ1 Evsh1). lia.
    + rewrite Efr1. lia.
    + rewrite (cr_compN_skp0 C KC phi g1 Hska), (cr_comp_pend C KC phi g1 Ea0). lia.
    + lia.
    + exact HA'.
    + intros [ga ra0] s' cf' (Σ' & HA2 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk').
      cbv beta iota in Hcr', Hlk' |- *. cbn [fst] in Hcr', Hlk'.
      (* gz_comp's facts, from its post *)
      destruct (asta_eq RT Σ' _ _ cf' HA2) as (ms2 & [Hpost2 _] & _).
      destruct Hpost2 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                          _ & _ & _ & _ & _ & HR2).
      destruct HR2 as (((_ & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & Hsz2 & Hxp2 & _ & Hd2 & Hr0 & Hs02 & _).
      cbn [fst snd] in Hf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hused2, Hsz2, Hxp2, Hd2, Hr0, Hs02.
      pose proof (Hr0 Hsz) as Era. subst ra0. change (0 =? -1) with false. cbv iota.
      assert (Hsza : g_size ga <> 0) by (rewrite (Hsz2 Hsz); exact Hsz).
      assert (Hwa : w_okA g ga).
      { eapply (w_ok_backA g g1 ga); [exact Hw1 | exact Hfresh2 | exact Hmsg2 | exact Hout2 | exact Hwb2 | lia | lia
                                     | intros _ Ha; exfalso; exact (Ha Hs02)]. }
      assert (Hskpa : gz_skp ga = 0).
      { assert (U1 : gz_used g1 = x_pos (g_x g1) + gz_skp g1) by (unfold gz_used, gz_skp; destruct (g_seek g1 =? 0); lia).
        assert (U2 : gz_used ga = x_pos (g_x ga) + gz_skp ga) by (unfold gz_used, gz_skp; destruct (g_seek ga =? 0); lia).
        lia. }
      assert (Eselfa : addr (g_self ga) = addr (g_self g)).
      { pose proof Hf2 as [[Hfile2 _] _]. cbn in Hfile2. first [exact Hfile2 | (symmetry; exact Hfile2)]. }
      (* back at 0x8adcc, to deflateParams' call *)
      eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf') _
                (sp_at g ga lv st s s' m c lo Σ' ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0x9b340)
                cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA2)).
      * intros ms3 [Hpost3 Haft3].
        destruct Hpost3 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                            -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
        destruct Haft3 as (HART3 & Hmi3 & Hstk3). rewrite Esp in Hstk3. cbn [ms_mem] in HART3, Hmi3, Hstk3.
        destruct HR3 as (((He0 & Hf3) & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & Herr3).
        cbn [fst snd] in He0, Hf3. subst e0.
        replace (ret_pc (wz 0x9b334)) with (wz 0x9b334) by (apply bv_eq; vm_compute; reflexivity).
        assert (HXo : forall y : Z, bv_unsigned sp + -80 <= y < bv_unsigned sp -> outside ERRNO_IV y).
        { intros y Hy. pose proof (af_sp0_range RT AF Σ' m3 HART3) as Q. unfold ERRNO_IV, TP_A. cbn [outside].
          split; [|exact I]. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia. }
        assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1r s2 s3 s4 s5 s6 s7)).
        { apply (rw_cells_agree bsegs m1 m3 _ _ FR1). intros y1 Hy1.
          eapply Labove; [exact Hfr3| rewrite Esp; lia| apply HXo; unfold sp_frame in Hy1;
                                                      cbn [cells_size csize Nat.add Z.of_nat] in Hy1; lia]. }
        assert (Hfr13 : frame c s s' m m3 sp ERRNO_IV).
        { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3 ltac:(rewrite Esp; lia)
                                                  (fun y2 Hy2 => Hy2))). }
        eapply evt_mono; [apply (sp_wcret (addr (g_self g)) 0); left; reflexivity|].
        intros ms4 ->. change (0 =? -1) with false; cbv iota. unfold sp_at. do 19 eexists. split; [reflexivity|].
        split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr13|]. split; [exact Hf3|].
        split; [exact HART3|]. split; [exact Hmi3|]. split; [exact Hstk3|]. split; [exact FR3|].
        split; [exact Hwa|]. split; [rewrite Hd2; exact Hda|]. split; [exact Hskpa|]. split; [exact Eselfa|].
        split; [| exact Herr3].
        apply (sz_keep_trans _ _ _ Hszk1).
        destruct Hwb2 as (Emd2 & _ & _).
        apply sz_keep_of; [exact Emd2 | exact Hsz2 | intros E; exfalso; exact (Hsz E) | lia].
      * intros ms5 c5 Hat5 HA5.
        refine (sp_dpA g ga lv st s s' m c lo Σ Σ' (fun _ => True) (cfg_model cf') c5 ra sp gp tp s0 s1r s2 s3 s4 s5
                  s6 s7 s8 s9 s10 s11 ms5 Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr fdfs_only_true mat_stable_true Hsza
                  Hs02 Hat5 _ HA5).
        split; [rewrite Hfr'; exact Efr1|].
        split; [rewrite (cr_compN_skp0 C KC phi g1 Hska), (cr_comp_pend C KC phi g1 Ea0), (cr_backN_skp0 C KC phi ga Hskpa) in Hcr'; unfold cr_back in Hcr'; lia|].
        split; [congruence|]. split; [congruence|]. split; [lia|].
        exact (live_keep_trans _ _ _ _ _ _ _ Hlk1 Hlk').
Qed.

(** The size test (0x8ad80) on: no buffers, straight to the stores (0x8adf8); else [sp_inner]. *)
Lemma sp_buf : forall (g g1 : G) (lv st : Z) (s s1 : St) (m : mem) (c : Cl) (lo : Z) (Σ Σ1 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ms : machine_state),
  in_int lv -> in_int st ->
  lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzsetparams <= FRAMES_MAX)%nat ->
  cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + KP + cr_of FGz_error <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzsetparams) <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc -> wr_ok s (g_fd g) ->
  sp_at80 g g1 lv st s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  sp_acct g g1 Σ Σ1 KP ->
  ASTA RT Σ1 (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF
    (if negb (g_size g1 =? 0) then
       gbind gops (if negb (s_ain (g_strm g1) =? 0) then gz_comp gops gfuel g1 Z_BLOCK else gret gops (g1, 0))
         (fun x => let '(ga, ra0) := x in
            if ra0 =? -1 then gret gops (ga, -1)
            else match s_z (g_strm ga) with
                 | ZDef d => let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) lv st in
                             gret gops (out_put outb (set_z (ZDef d') ga), 0)
                 | _ => gunr gops
                 end)
     else gret gops (g1, 0))
    s1 (sp_Q1 g lv st s m c lo Σ ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hdparams Hfk_dp Hstk_dp Hcpc_dp cfk_of cstack_of cpc_of Hcomp2 Hfkc Hstk_c Hpcc Hlvz Hfkz Hzrd_weak Hwr_frame Halign HKP Hnobs Hstk_rt pc_of gunr_munr gbind_mbind gret_mret AF Hlaws client.
  intros g g1 lv st s s1 m c lo Σ Σ1 PMc mo0 cf ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
         Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hfd HM Hwok Hat Hacct HA.
  destruct (Z.eq_dec (g_size g1) 0) as [Hsz|Hsz].
  2:{ replace (negb (g_size g1 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hsz).
      cbv iota. rewrite gbind_mbind.
      exact (sp_inner g g1 lv st s s1 m c lo Σ Σ1 PMc mo0 cf ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
               Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hfd HM Hwok Hsz Hat Hacct HA). }
  replace (negb (g_size g1 =? 0)) with false by (rewrite Hsz; reflexivity). cbv iota.
  rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 PMc mo0 _
           (sp_at g g1 lv st s s1 m c lo Σ1 ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0x9b354) cf HM HA).
  - intros ms0 <-.
    destruct Hat as (m1 & junk & r0 & t0 & t1 & t2 & a0 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4
                     & t5 & t6 & F & fc & -> & Hfc & Henv1 & Hfr1 & Hf1 & HART1 & Hmi1 & Hstk1 & FR1 & Hw1 & Hda & Hska
                     & Eself & Hszk1 & Herrno1).
    pose proof Henv1 as (Henv1' & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1).
    pose proof Hw1 as (Hapi1 & Emd1 & Hmw & _).
    assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
    pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1].
    destruct (Hok1 g1 eq_refl) as [_ [Hnz1 _]].
    assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)).
    { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
      rewrite Eself in X. exact X. }
    pose proof (Halign _ _ _ _ _ _ _ Henv1') as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
    rewrite Eself in HA8.
    pose proof (af_live_range RT AF Σ1 m1 _ _ HART1 INA) as (_ & HAe & _).
    pose proof (af_sp0_range RT AF Σ1 m1 HART1) as SP0R.
    assert (HAh : addr (g_self g) + 248 < 2 ^ 47)
      by (clear - HAe SP0R; unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
    pose proof Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0
                         & pad1 & p1 & p2 & Hhead & _).
    assert (Hhead0 : rw_cells bsegs m1 (addr (g_self g))
              (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) GZ_WRITE (g_fd g1) (addr (fst (g_path g1))) (g_size g1)
                 (g_want g1) inp outp 0 how start eof past (g_level g1) (g_strategy g1) rst skip (g_seek g1)
                 (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1))
      by (rewrite <- Hmw1; rewrite Hda in Hhead; exact Hhead).
    eapply evt_mono.
    + eapply (sp_wsz0 RT AF (addr (g_self g))).
      all: first [exact Hnz1 | exact HA8 | exact HAh | exact HART1 | exact INA | exact Hhead0 | exact Hmi1
                 | exact Hsz].
    + intros ms1 (a1' & a2' & ->). unfold sp_at. do 19 eexists. split; [reflexivity|].
      split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|]. split; [exact Hf1|].
      split; [exact HART1|]. split; [exact Hmi1|]. split; [exact Hstk1|]. split; [exact FR1|].
      split; [exact Hw1|]. split; [exact Hda|]. split; [exact Hska|]. split; [exact Eself|]. split; [exact Hszk1| exact Herrno1].
  - intros c' Hc'. destruct (asta_unpin RT Σ1 PMc _ _ c' Hc') as [HA' _].
    unfold sp_Q1. cbn [fst snd]. split; [reflexivity|].
    exists Σ1. split; [exact (asta_true RT Σ1 PMc _ c' HA')|].
    destruct Hacct as (Efr1 & Hcr1 & Esp01 & Evsh1 & Hlv1 & Hlk1).
    split; [exact Efr1|]. split; [lia|]. split; [exact Esp01|]. split; [exact Evsh1|]. split; [exact Hlv1| exact Hlk1].
Qed.

(** gz_zero's result keeps [w_okA] of the entry handle (the seek it cleared counted in [gz_used]; PGzflushB's
    [fl_wok_zero]). *)
Lemma sp_wok_zero : forall (g g1 : G), api_ok (Some g) -> g_mode g = GZ_WRITE -> g_seek g <> 0 -> gz_ok g ->
  fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> w_back (set_seek 0 g) g1 ->
  gz_used g1 <= gz_used (set_seek 0 g) + g_skip g -> x_pos (g_x (set_seek 0 g)) <= x_pos (g_x g1) ->
  s_ain (g_strm g1) = 0 -> w_okA g g1.
Proof using Hclkeep Hcl_errno Hfk_e Hcr_e Hstk_e Hfk_dp cfk_of Hfkc Hlvz Hfkz lv_of fk_of.
  intros g g1 Hapi Hmw Hsk Hgok Hfr Hmsg Hout Hwb Hu Hx Hs0.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (Ug : gz_used g = x_pos (g_x g) + g_skip g).
  { unfold gz_used. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk). reflexivity. }
  assert (Ug0 : gz_used (set_seek 0 g) = x_pos (g_x g)) by (unfold gz_used; cbn; lia).
  eapply (w_ok_backA g (set_seek 0 g) g1); [| exact Hfr | exact Hmsg | exact Hout | exact Hwb | | exact Hx
                                         | exact (fun _ H => False_ind _ (H Hs0))].
  - split; [intros g' E; injection E as <-; exact (Hapi g eq_refl)|].
    split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|].
    split; [rewrite Ug0, Ug; lia | cbn; lia].
  - rewrite Ug0 in Hu. rewrite Ug. lia.
Qed.

(** [keeps] for a footprint covered by the kept one (to hand gz_error's kept footprint to [rel_err_live]). *)
Lemma sp_keeps_sub : forall (W W' : list (Z * Z)) (m m' : mem),
  (forall z, outside W z -> outside W' z) -> keeps bsegs W m m' -> keeps bsegs W' m m'.
Proof using.
  intros W W' m m' Hs Hk x Hx. apply Hk. intros Ho. apply Hx. apply Hs. exact Ho.
Qed.

Lemma sp_disj_drop : forall (a b c : list (Z * Z)), ivs_disjoint (a ++ b ++ c) -> ivs_disjoint (a ++ c).
Proof using.
  induction a as [|x a IH]; intros b c; cbn [app ivs_disjoint].
  - induction b as [|y b IHb]; cbn [app ivs_disjoint]; [exact (fun H => H)| intros [_ H]; exact (IHb H)].
  - intros [H1 H2]. split; [| exact (IH b c H2)].
    apply Forall_app in H1 as [F1 F2]. apply Forall_app in F2 as [_ F3]. apply Forall_app. split; assumption.
Qed.

Lemma sp_fall_drop : forall (P : Z * Z -> Prop) (a b c : list (Z * Z)), Forall P (a ++ b ++ c) -> Forall P (a ++ c).
Proof using.
  intros P a b c H. apply Forall_app in H as [H1 H2]. apply Forall_app in H2 as [_ H3]. apply Forall_app.
  split; assumption.
Qed.

Theorem gzsetparams_okA : gzsetparams_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                            iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0 KP.
Proof using Hdparams Hfk_dp Hstk_dp Hcpc_dp cfk_of cstack_of cpc_of Hcomp2 Hfkc Hstk_c Hpcc Hzero Hlvz Hfkz Hstk_z Hpcz Hzrd_weak Hwr_frame Halign HKP HPHI0 HKC HC Hcri Hnobs Hstk_rt Hpc gunr_munr gbind_mbind gret_mret AF Hzri Hzrd Hlaws client Hpc_e Hstk_e Hfk_e Hcr_e HERR Hclkeep Hcl_errno Hdblen Hphi Hiblen.
  unfold gzsetparams_stmtAr, call_contract_Ar. intros f file level strategy Hlv Hst Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Ha1 & Ha2 & Hwok & Herrno) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite gzw_wz in Ha1, Ha2. subst a1 a2.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst0 & Hsp0 & Hrt & Htop & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  (* the returns that keep the handle *)
  assert (Hexit : forall v : Z, - 2 ^ 63 <= v < 2 ^ 63 ->
    (forall m1 : mem, ART RT Σ m1 -> mem_inv bsegs m1 ->
       GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m1 file f ->
       evt bsegs (fun ms' => exists s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7', ms' =
                    MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' (wz v) a1' a2' a3' a4' a5' a6' a7'
                            s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz 0x9b3a8) fc None m1 (seg_rom bsegs))
         (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (wz (-2)) (wz level) (wz strategy) a3 a4 a5
                  a6 a7 s2 s3 a0 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x9b1d0) fc None m1 (seg_rom bsegs))) ->
    implMA bsegs node nstep obsF (gret gops (f, v)) s
      (fun r s' cf' => exists Σ' : rts RT,
         ASTA RT Σ' (fun _ => True) (spost Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s') cf'
         /\ rt_frames RT Σ' = rt_frames RT Σ
         /\ rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) f + KP + cr_of FGz_error)
            + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
         /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
         /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzsetparams)%nat
         /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst r))) cf).
  { intros v Hv MID. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (spost Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, v) s) cf Hms HAp).
    - intros ms <-.
      exact (sp_early addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames Hlaws
               Hzrd Hzri RT AF stack_of Hstk_rt Hclkeep Hcl_errno f file v ra sp gp tp t0 t1 t2 s0 s1 a0 (wz level) (wz strategy) a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hlo Hfc HART Hcall Hapi
               Hv Herrno MID).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity|]].
      split; [cbn [fst]; pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f Hcri); lia|].
      split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]. }
  unfold gzsetparams.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    destruct Hat as [[Hfile _] Ha0]. cbn in Hfile. subst file a0.
    cbv beta iota. apply Hexit; [unfold Z_STREAM_ERROR; lia|].
    intros m1 _ _ _. zstep. first [if_lit | if_true].
    apply evt_done. do 15 eexists. reflexivity. }
  pose proof Hat as [[[Hfile _] Hok] Ha0]. cbn in Hfile. subst file. subst a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (_ & HAe & _).
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  cbv beta iota.
  destruct (not_writing g || negb (g_direct g =? 0)) eqn:Enw.
  { (* not writing, an error, or direct: Z_STREAM_ERROR *)
    apply Hexit; [unfold Z_STREAM_ERROR; lia|].
    intros m1 HART1 Hmi1 Hf1.
    pose proof Hf1 as [[_ Hrel1] _].
    destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                       p1 & p2 & Hhead & _).
    assert (L16 : (16 <= length pad0)%nat) by (eapply GzHead14.head_cells_pad0_len; exact Hhead).
    pose proof (sp_again g pad0 L16) as Hagp.
    assert (Hmt : g_mode g <> GZ_WRITE \/ (g_err g <> 0 /\ g_again g = 0) \/ g_direct g <> 0).
    { unfold not_writing in Enw. apply orb_true_iff in Enw as [E|E]; [apply orb_true_iff in E as [E|E]|].
      - apply negb_true_iff, Z.eqb_neq in E. left. exact E.
      - apply andb_true_iff in E as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
        right; left. exact (conj E1 E2).
      - apply negb_true_iff, Z.eqb_neq in E. right; right. exact E. }
    assert (Hag31 : - 2 ^ 31 <= g_again g < 2 ^ 31) by (clear - Hagain; unfold in_int in Hagain; lia).
    eapply evt_mono.
    - eapply (sp_wnot RT AF (addr (g_self g))).
      all: first [exact Hnz | exact HA8 | exact HAh | exact Hag31 | exact Hagp | exact HART1 | exact INA | exact Hhead
                 | exact Hmt | exact Hmi1
                 | (clear - Hmode; unfold in_int in Hmode; lia) | (clear - Herr; unfold in_int in Herr; lia)
                 | (clear - Hdirect; unfold in_int in Hdirect; lia)].
    - intros ms (s0' & a3' & a4' & a5' & s5' & s6' & ->). do 15 eexists. reflexivity. }
  assert (Hmw : g_mode g = GZ_WRITE /\ (g_err g = Z_OK \/ g_again g <> 0) /\ g_direct g = 0).
  { unfold not_writing in Enw. apply orb_false_iff in Enw as [E1 E3]. apply orb_false_iff in E1 as [E1 E2].
    apply negb_false_iff, Z.eqb_eq in E1. apply negb_false_iff, Z.eqb_eq in E3.
    apply andb_false_iff in E2 as [E2|E2].
    - apply negb_false_iff, Z.eqb_eq in E2. split; [exact E1| split; [left; exact E2| exact E3]].
    - apply Z.eqb_neq in E2. split; [exact E1| split; [right; exact E2| exact E3]]. }
  destruct Hmw as (Hmw & Hew & Hdir0).
  (* 1.4: gz_error(state, Z_OK, NULL) before the level test *)
  rewrite gbind_mbind.
  pose proof (proj1 Hat) as Hf0.
  pose proof Hf0 as Hf0c. destruct Hf0c as [[_ Hrel0] _].
  destruct Hrel0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & Hdisj0 & Hrng0).
  destruct (sp_err_pre g Hdisj0 Hrng0) as [HOr Hmr].
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (_ & _ & _ & Hmok & _ & _).
  pose proof (HERR g Z_OK None 0 (sp_orest g)) as HE0.
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-.
    exact (sp_atcall g level strategy ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6 F fc m c s lo Σ Henv (proj1 Hat) Hlo HART Hcall Hapi Hmw Hew Hdir0). }
  intros ms' c' (m1 & junk & a3' & a4' & a5' & -> & Henv1 & Hfr1 & Hf1 & HART1 & Hmi1 & Hstk1 & FR1) HA1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] _].
  destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (HE0 nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_OK; lia) Herr Hnz
                ltac:(unfold GZ_STATE_SIZE in *; lia) Hplen
                ltac:(unfold sp_orest; apply in_or_app; right; left; reflexivity) (sp_orest_len g) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst0 as (Hlo0 & _ & _).
  pose proof Hrt as Hrt'. unfold RT_STACK in Hrt', Hstk_rt.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  pose proof Hlaws as (_ & _ & _ & Lperm & _).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA1.
  { exact HE. }
  { pose proof (sp_owned_perm g) as P.
    destruct Henv1 as (E1 & E2 & E3 & E4 & E5 & E6).
    split; [exact (Lperm _ _ _ _ _ _ _ _ P E1)|]. split; [exact E2|].
    split; [exact (Permutation_Forall P E3)|]. split; [exact E4|]. split; [exact E5|].
    rewrite <- (Permutation_length P). exact E6. }
  { split; [exact Hhead1|]. split; [split; [exact (proj1 (proj1 (proj2 (proj2 (proj2 Hmem1))))) | assumption]|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp80. lia. }
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc (cfg_model cf) Hfd). }
  { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
  { exact HART1. }
  { split; [rewrite Esp80; exact Hstk1|]. split; [exact Hsp0|].
    split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia|].
    rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  { rewrite Esp80. lia. }
  { lia. }
  { assert (NN : 0 <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)) by (eapply cr_flusho_nonneg; first [assumption | lia | (unfold in_int in *; lia)]). lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfre & Hcre & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (msE & [HpE HaE] & HAq).
  destruct HpE as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & mE &
                   EmsE & HfcE & HenvE & HfrE & HkpE & HRE).
  assert (HerrE : errno_cellA mE).
  { exact (sp_errno_frameM _ _ _ _ _ _ HfrE (sp_errno_frameM _ _ _ _ _ _ Hfr1 Herrno)). }
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LtransE & LmonoE & LaboveE & _ & _).
  assert (Hfr1E : frame c s st1 m mE sp []).
  { exact (LtransE _ _ _ _ _ _ _ _ _ Hfr1 (LmonoE _ _ _ _ _ sp _ [] [] HfrE ltac:(rewrite Esp80; lia)
                                            (fun y2 Hy2 => Hy2))). }
  assert (FRE : rw_cells bsegs mE (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7)).
  { apply (rw_cells_agree bsegs m1 mE _ _ FR1). intros y1 Hy1.
    eapply LaboveE; [exact HfrE| rewrite Esp80; lia| exact I]. }
  destruct HRE as ((h' & e' & msg' & Eg' & He' & Hh') & HmokE & HnoneE & HheadE & _).
  subst g'. pose proof (HnoneE eq_refl) as En. change (msg' = None) in En. subst msg'. clear HnoneE.
  cbv beta.
  assert (Hgok1 : gz_ok (set_msg None (set_err e' (set_have h' g)))).
  { apply (gz_ok_errB g _ Z_OK Hgok); [| unfold in_int, Z_OK; lia].
    exists h', e', None. split; [reflexivity| split; assumption]. }
  assert (Hapi1 : api_ok (Some (set_msg None (set_err e' (set_have h' g))))).
  { intros g0 E. injection E as <-. destruct (Hapi g eq_refl) as (Q1 & Q2 & Q3).
    split; [exact Q1|]. split.
    - intros Hm. destruct (Q2 Hmw) as (W1 & W2 & W3 & _ & W5 & W6 & W7).
      split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [intros _; reflexivity|].
      split; [exact W5|]. split; [exact W6| exact W7].
    - intros Hr. exfalso. cbn in Hr. rewrite Hmw in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate. }
  assert (Hw1 : w_okA g (set_msg None (set_err e' (set_have h' g)))).
  { split; [exact Hapi1|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|].
    split; [unfold gz_used, gz_skp; cbn; lia | cbn; lia]. }
  assert (Hszk1 : sz_keep (Some g) (Some (set_msg None (set_err e' (set_have h' g)))))
    by (apply sz_keep_of; [reflexivity| intros _; reflexivity| intros E; left; exact E| apply Z.le_refl]).
  assert (INA1 : In (addr (g_self g), 248) (rt_live RT Σ1)).
  { pose proof HenvE as (_ & _ & HlvE & _). inversion HlvE as [|? ? X _]. exact X. }
  assert (Hmw1 : g_mode (set_msg None (set_err e' (set_have h' g))) = GZ_WRITE) by exact Hmw.
  assert (Hdir1 : g_direct (set_msg None (set_err e' (set_have h' g))) = 0) by exact Hdir0.
  try (replace (ret_pc (wz 0x9b278)) with (wz 0x9b278) in EmsE by (apply bv_eq; vm_compute; reflexivity)).
  pose proof HaE as (HARTE & HmiE & HstkE). cbn [ms_mem] in HARTE, HmiE, HstkE.
  rewrite Esp80 in HstkE.
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  (* the handle after gz_error at mE *)
  assert (Ek : forall iv, In iv (fp_of addr (sp_orest g)) ->
             In iv ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (sp_orest g)))
    by (intros iv Hiv; right; exact Hiv).
  assert (Hrel1E : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mE (addr (g_self g))
                     (set_msg None (set_err e' (set_have h' g)))).
  { exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact HheadE|].
    split.
    { apply (rw_cells_agree bsegs m1 mE _ _ Hzs1). eapply keeps_agree_iv; [exact HkpE| left; reflexivity| lia|].
      rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
    pose proof Hfields1 as Hfl1. destruct Hfl1 as (Hfi & Hfo & _).
    split.
    { destruct Hfields1 as (Hf1' & Hf2' & Hf3' & Hf4' & Hf5' & Hf6' & Hf7' & Hf8').
      split; [exact Hf1'|]. split; [exact Hf2'|].
      split; [intros Hol _; apply Hf3'; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
      split; [exact Hf4'|]. split; [exact Hf5'|]. split; [exact Hf6'|]. split; [exact Hf7'| exact Hf8']. }
    split.
    { destruct Hmem1 as (Hin & Hou & Huser & Hpath1 & _).
      split.
      { intros Hsz. destruct (Hfi Hsz) as (pi & Epi & Einp). subst inp.
        apply (u8arr_agree bsegs m1 mE _ _ (Hin Hsz)).
        eapply keeps_agree_iv; [exact HkpE| apply Ek; unfold sp_orest; rewrite (proj2 (Z.eqb_neq _ _) Hsz);
          unfold buf_allocs at 1; rewrite Epi; left; reflexivity | cbn [fst snd]; lia|].
        { cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. } }
      split.
      { intros Hol. pose proof Hol as (Hsz & _). destruct (Hfo Hol) as (po & Epo & Eoutp). subst outp.
        apply (u8arr_agree bsegs m1 mE _ _ (Hou Hol)).
        eapply keeps_agree_iv; [exact HkpE| apply Ek; unfold sp_orest; rewrite (proj2 (Z.eqb_neq _ _) Hsz);
          unfold fp_of; rewrite !map_app; apply in_or_app; left; apply in_or_app; right; unfold buf_allocs;
          rewrite Epo; left; reflexivity | cbn [fst snd]; lia|].
        cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
      split.
      { intros Ha. pose proof (Hsrc Ha) as (off & Eo). specialize (Huser Ha). cbn [set_msg set_err set_have set_x g_strm] in *.
        rewrite Eo in Huser |- *. exact Huser. }
      split.
      { apply (u8arr_agree bsegs m1 mE _ _ Hpath1).
        eapply keeps_agree_iv; [exact HkpE| apply Ek; unfold sp_orest, fp_of; rewrite map_app; apply in_or_app;
          right; left; reflexivity | cbn [fst snd]; lia|].
        cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
      intros p bs E. discriminate E. }
    split.
    { unfold gz_zstate in Hz1 |- *. cbn [set_msg set_err set_have set_x g_strm].
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
      - destruct Hz1 as (j & Hj). exists j. apply (rw_cells_agree bsegs m1 mE _ _ Hj).
        eapply keeps_agree_iv; [exact HkpE| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
        cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      - destruct Hz1 as (Hzr & Eti & Eto). split; [| split; assumption].
        apply (Hzrd _ m1 mE _ d Hzr). eapply keeps_sub; [exact HkpE|]. apply not_outside_sub.
        apply Forall_cons.
        + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
          cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
        + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
          right. unfold sp_orest, fp_of. rewrite map_app. apply in_or_app. right. right.
          unfold z_allocs. rewrite Ez. exact Hiv.
      - destruct Hz1 as (Hzr & Eti & Eto). split; [| split; assumption].
        apply (Hzri m1 mE _ i Hzr). eapply keeps_sub; [exact HkpE|]. apply not_outside_sub.
        apply Forall_cons.
        + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
          cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
        + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
          right. unfold sp_orest, fp_of. rewrite map_app. apply in_or_app. right. right.
          unfold z_allocs. rewrite Ez. exact Hiv. }
    assert (Efp0 : gz_fp addr dblocks iblocks g =
                   ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                      :: fp_of addr ((if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                                     ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]))
                   ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, msg_allocs, fp_of. cbn [map app]. rewrite !map_app. cbn [map app].
      rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
    assert (Efp1 : gz_fp addr dblocks iblocks (set_msg None (set_err e' (set_have h' g))) =
                   ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                      :: fp_of addr ((if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                                     ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]))
                   ++ fp_of addr (z_allocs dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, msg_allocs, fp_of.
      cbn [set_msg set_err set_have set_x g_msg g_self g_size g_in g_out g_path g_strm map app].
      rewrite !map_app. cbn [map app]. rewrite ?map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
    rewrite Efp1. rewrite Efp0 in Hdisj1, Hrng1.
    split; [exact (sp_disj_drop _ _ _ Hdisj1)| exact (sp_fall_drop _ _ _ _ Hrng1)]. }
  assert (Hf1E : GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks st1 mE (addr (g_self g))
                   (Some (set_msg None (set_err e' (set_have h' g))))).
  { split; [split; [reflexivity| exact Hrel1E]|]. intros g0 E. injection E as <-.
    split; [exact Hgok1| split; [exact Hnz| exact Hhi]]. }
  try (rewrite EmsE in HARTE, HmiE, HstkE; cbn [ms_mem] in HARTE, HmiE, HstkE).
  pose proof HheadE as GH. unfold head_cells in GH.
  change (g_mode (set_msg None (set_err e' (set_have h' g)))) with (g_mode g) in GH.
  change (g_direct (set_msg None (set_err e' (set_have h' g)))) with (g_direct g) in GH.
  change (g_level (set_msg None (set_err e' (set_have h' g)))) with (g_level g) in GH.
  change (g_strategy (set_msg None (set_err e' (set_have h' g)))) with (g_strategy g) in GH.
  rewrite Hmw, Hdir0 in GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply GzHead14.head_cells_pad0_len; exact HheadE).
  pose proof (sp_again (set_msg None (set_err e' (set_have h' g))) pad0 L16) as Hagp.
  assert (Hag31 : - 2 ^ 31 <= g_again g < 2 ^ 31) by (clear - Hagain; unfold in_int in Hagain; lia).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  change (g_level (set_msg None (set_err e' (set_have h' g)))) with (g_level g).
  change (g_strategy (set_msg None (set_err e' (set_have h' g)))) with (g_strategy g).
  destruct ((level =? g_level g) && (strategy =? g_strategy g)) eqn:Esame.
  { (* the same level and strategy: Z_OK *)
    apply andb_true_iff in Esame as [El Es]. apply Z.eqb_eq in El. apply Z.eqb_eq in Es. subst level strategy.
    rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
             (spost Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                (Some (set_msg None (set_err e' (set_have h' g))), Z_OK) st1) cf1 mat_stable_true
             (asta_pin RT Σ1 _ _ cf1 HAq)).
    - intros ms <-. rewrite EmsE.
      eapply evt_cut.
      { eapply (sp_wsame RT AF (addr (g_self g))).
        all: first [exact Hnz | exact HA8 | exact HAh | exact HARTE | exact INA1 | exact GH | exact HmiE | exact Hagp
                   | exact Hag31
                   | (clear - Hlevel; unfold in_int in Hlevel; lia) | (clear - Hstrat; unfold in_int in Hstrat; lia)].
 }
      intros ms2 (a3'' & ->).
      eapply (sp_exit addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames Hlaws
                RT (Some g) (addr (g_self g)) (Some (set_msg None (set_err e' (set_have h' g))), Z_OK) Σ1
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m mE lo).
      + exact Henv0.
      + exact HenvE0.
      + exact HtpE.
      + exact HliveE.
      + exact HclE.
      + exact HcfE.
      + exact HbdE.
      + exact (LmonoE c s st1 m mE sp sp [] ERRNO_IV Hfr1E (Z.le_refl _) (fun _ _ => I)).
      + exact FRE.
      + exact HARTE.
      + exact HmiE.
      + exact HstkE.
      + unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite gzw_wz; reflexivity| exact Hf1E]|].
        split; [unfold Z_OK; lia|]. split; [exact (w_ok_stepA g _ Hw1) | exact Hapi1].
      + exact Hszk1.
      + exact HerrE.
      + exact HfcE.
      + lia.
      + exact Hsp63.
    - intros cq Hcq. destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf1) _ cq Hcq) as [HA' _].
      exists Σ1. split; [exact HA'|]. split; [exact Hfre|].
      split.
      { cbn [fst].
        replace (cr_backo C KC phi (Some (set_msg None (set_err e' (set_have h' g))))) with
          (cr_backo C KC phi (Some g)) by (destruct g; reflexivity).
        pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) (Some g) Hcri). lia. }
      split; [exact Hsp01|]. split; [exact Hvs1|]. split; [lia|].
      cbn [fst]. apply (live_keep_perm_l _ _ _ _ _ _ (sp_owned_perm g)).
      apply (live_keep_perm_r _ _ _ _ _ _ (Permutation_sym (sp_owned_perm (set_msg None (set_err e' (set_have h' g)))))).
      exact Hlk1. }
  (* a new level or strategy *)
  assert (HN : level <> g_level g \/ strategy <> g_strategy g).
  { apply andb_false_iff in Esame as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
  pose proof Hfields1 as (_ & _ & _ & _ & _ & Eskip & _).
  assert (Hlv31 : - 2 ^ 31 <= level < 2 ^ 31) by (clear - Hlv; unfold in_int in Hlv; lia).
  assert (Hst31 : - 2 ^ 31 <= strategy < 2 ^ 31) by (clear - Hst; unfold in_int in Hst; lia).
  assert (Hgl31 : - 2 ^ 31 <= g_level g < 2 ^ 31) by (clear - Hlevel; unfold in_int in Hlevel; lia).
  assert (Hgs31 : - 2 ^ 31 <= g_strategy g < 2 ^ 31) by (clear - Hstrat; unfold in_int in Hstrat; lia).
  assert (HfrX : frame c s st1 m mE sp ERRNO_IV) by exact (LmonoE c s st1 m mE sp sp [] ERRNO_IV Hfr1E (Z.le_refl _) (fun _ _ => I)).
  rewrite gbind_mbind. unfold gz_seek_pending.
  change (g_skip (set_msg None (set_err e' (set_have h' g)))) with (g_skip g).
  destruct (Z.eq_dec (g_skip g) 0) as [Hsk|Hsk].
  - (* no skip pending *)
    replace (negb (g_skip g =? 0)) with false by (rewrite Hsk; reflexivity). cbv iota.
    rewrite (gret_mret _ ((set_msg None (set_err e' (set_have h' g))), 0)). apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    rewrite gbind_mbind.
    assert (Hskh : skip = 0) by (rewrite Eskip; exact Hsk).
    assert (Hskp1 : gz_skp (set_msg None (set_err e' (set_have h' g))) = 0)
      by (unfold gz_skp; cbn [set_msg set_err set_have set_x g_seek g_skip]; rewrite Hsk; destruct (g_seek g =? 0); reflexivity).
    change (g_size (set_msg None (set_err e' (set_have h' g)))) with (g_size g).
    destruct (Z.eq_dec (g_size g) 0) as [Hsz|Hsz].
    + (* nothing allocated: the level and strategy stored, 0 *)
      replace (negb (g_size g =? 0)) with false by (rewrite Hsz; reflexivity). cbv iota.
      rewrite (gret_mret _ ((set_msg None (set_err e' (set_have h' g))), 0)). apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
               (spost Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                  (Some (set_strategy strategy (set_level level (set_msg None (set_err e' (set_have h' g))))), Z_OK) st1) cf1 mat_stable_true
               (asta_pin RT Σ1 _ _ cf1 HAq)).
      * intros ms <-. rewrite EmsE.
        eapply evt_cut.
        { eapply (sp_wd0 RT AF (addr (g_self g))).
          all: first [exact Hnz | exact HA8 | exact HAh | exact HARTE | exact INA1 | exact GH | exact HmiE | exact Hagp
                     | exact Hag31 | exact HN | exact Hskh | exact Hlv31 | exact Hst31 | exact Hgl31 | exact Hgs31]. }
        intros ms1 (b2' & b3' & ->).
        eapply evt_cut.
        { eapply (sp_wsz0 RT AF (addr (g_self g))).
          all: first [exact Hnz | exact HA8 | exact HAh | exact HARTE | exact INA1 | exact GH | exact HmiE | exact Hagp
                     | exact Hag31 | exact Hsz]. }
        intros ms2 (b0' & b2'' & ->).
        eapply (sp_fin_exit g (set_msg None (set_err e' (set_have h' g))) level strategy s st1 m mE c lo Σ1).
        all: first [exact Henv0 | exact HenvE | exact HfrX | exact Hf1E | exact HARTE | exact HmiE | exact HstkE
                   | exact FRE | exact HerrE | exact Hmw1 | exact Hdir1 | reflexivity | exact Hlv | exact Hst | exact HfcE
                   | exact (w_ok_stepA g _ (sp_wok_setlsA g _ level strategy Hw1))
                   | exact (sp_api_setlsA _ level strategy Hapi1)
                   | (apply sz_keep_of; [reflexivity| intros _; reflexivity| intros E; left; exact E| apply Z.le_refl])
                   | (rewrite Hsp01; exact Hsp0)
                   | (clear - Hlo Hstk_rt; unfold RT_STACK in *; lia)
                   | exact Hsp63
                   | idtac].
        all: exact (wz 0).
      * intros cq Hcq. destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf1) _ cq Hcq) as [HA' _].
        exists Σ1. split; [exact HA'|]. split; [exact Hfre|].
        split.
        { cbn [fst].
          replace (cr_backo C KC phi (Some (set_strategy strategy (set_level level (set_msg None (set_err e' (set_have h' g))))))) with
            (cr_backo C KC phi (Some g)) by (destruct g; reflexivity).
          pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) (Some g) Hcri). lia. }
        split; [exact Hsp01|]. split; [exact Hvs1|]. split; [lia|].
        cbn [fst]. apply (live_keep_perm_l _ _ _ _ _ _ (sp_owned_perm g)).
        apply (live_keep_perm_r _ _ _ _ _ _ (Permutation_sym (sp_owned_perm (set_strategy strategy (set_level level (set_msg None (set_err e' (set_have h' g)))))))).
        exact Hlk1.
    + (* the buffers set: gz_comp if input is pending, deflateParams, then the stores *)
      replace (negb (g_size g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hsz).
      cbv iota. rewrite gbind_mbind.
      apply (implMA_bindK nstep Hnobs).
      eapply implMA_mono.
      { eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
                  (sp_at80 g (set_msg None (set_err e' (set_have h' g))) level strategy s st1 m c lo Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                  cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAq)).
        - intros ms <-. rewrite EmsE.
          eapply evt_mono.
          + eapply (sp_wd0 RT AF (addr (g_self g))).
            all: first [exact Hnz | exact HA8 | exact HAh | exact HARTE | exact INA1 | exact GH | exact HmiE | exact Hagp
                       | exact Hag31 | exact HN | exact Hskh | exact Hlv31 | exact Hst31 | exact Hgl31 | exact Hgs31].
          + intros ms1 (b2' & b3' & ->).
            unfold sp_at80. do 19 eexists. split; [reflexivity|].
            split; [exact HfcE|]. split; [exact HenvE|]. split; [exact HfrX|]. split; [exact Hf1E|].
            split; [exact HARTE|]. split; [exact HmiE|]. split; [exact HstkE|]. split; [exact FRE|].
            split; [exact Hw1|]. split; [exact Hdir1|]. split; [exact Hskp1|].
            split; [reflexivity|]. split; [exact Hszk1| exact HerrE].
        - intros ms' cq Hat80 HA1'.
          refine (sp_inner g (set_msg None (set_err e' (set_have h' g))) level strategy s st1 m c lo Σ Σ1 (fun _ => True) (cfg_model cf1) cq ra sp gp tp s0 s1
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms' Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr fdfs_only_true
                    mat_stable_true (Hwok g eq_refl Hmw) Hsz Hat80 _ HA1').
          split; [exact Hfre|].
          split.
          { replace (gz_Phi C KC phi (set_msg None (set_err e' (set_have h' g)))) with (gz_Phi C KC phi g) by (destruct g; reflexivity).
            erewrite cr_flusho_write by exact Hmw. unfold cr_flusha.
            pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri). lia. }
          split; [exact Hsp01|]. split; [exact Hvs1|]. split; [lia|].
          apply (live_keep_perm_l _ _ _ _ _ _ (sp_owned_perm g)).
          apply (live_keep_perm_r _ _ _ _ _ _ (Permutation_sym (sp_owned_perm (set_msg None (set_err e' (set_have h' g)))))).
          exact Hlk1. }
      intros r s' cq HQ.
      exact (sp_outer g level strategy s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' cq Henv0 Hlv
               Hst Hcall Hlo HQ).
  - (* a skip pending: gz_zero(state) (1.4: on [skip]) *)
    replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hsk).
    cbv iota.
    assert (Hskh : skip <> 0) by (rewrite Eskip; exact Hsk).
    assert (Hsee : g_seek g <> 0) by (rewrite Hseek; rewrite (proj2 (Z.eqb_neq _ _) Hsk); discriminate).
    assert (Hsk0 : 0 <= g_skip g) by lia.
    assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
    { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
        by (symmetry; apply Z.eqb_neq; exact Hsee). lia. }
    assert (Hskr : - 2 ^ 63 <= skip < 2 ^ 63) by (rewrite Eskip; lia).
    destruct (Hapi1 _ eq_refl) as (Hsrc1 & Hwa1 & _).
    destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & _).
    pose proof (Hzero (set_msg None (set_err e' (set_have h' g))) (addr (g_self g))) as HZ. rewrite Hpcz in HZ.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true
              (asta_pin RT Σ1 _ _ cf1 HAq)).
    { intros ms <-. rewrite EmsE.
      eapply (sp_wdz RT AF (addr (g_self g))).
      all: first [exact Hnz | exact HA8 | exact HAh | exact HARTE | exact INA1 | exact GH | exact HmiE | exact Hagp
                 | exact Hag31 | exact HN | exact Hskh | exact Hskr | exact Hlv31 | exact Hst31 | exact Hgl31 | exact Hgs31]. }
    intros ms' cq (b2' & b3' & ->) HA2.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HZ; [cbn; unfold POS_MAX in Hrm; lia | exact Hmw1 | exact Hrm | exact Hfresh1 | exact Hmsg1 | exact Hout1
                | exact Hsrc1 | exact Hroom1].
    + exact HenvE.
    + split; [split; [exact Hf1E| reflexivity]|]. split; [| exact HerrE].
      exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1E (Hwok g eq_refl Hmw)).
    + constructor.
    + rewrite Esp80. lia.
    + rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact HfcE.
    + exact (pin_fdfs_only (fun _ => True) (cfg_model cf1) fdfs_only_true).
    + exact (pin_mat_stable (fun _ => True) (cfg_model cf1) mat_stable_true).
    + exact HARTE.
    + split; [rewrite Esp80; exact HstkE|]. split; [rewrite Hsp01; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia|].
      rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp80. unfold rt_ceil in *. rewrite Hvs1. lia.
    + rewrite Hfre. lia.
    + assert (Ez1 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) (set_msg None (set_err e' (set_have h' g))) = cr_zeroa C KC phi PHI0 (cr_of FGz_init) g)
        by (destruct g; reflexivity).
      rewrite Ez1. rewrite cr_zeroa_counted
        by (unfold gz_skp; replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsee); reflexivity).
      erewrite cr_flusho_write in Hcr by exact Hmw. unfold cr_flusha in Hcr.
      pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri). lia.
    + lia.
    + exact HA2.
    + intros [g2 r1] s' cf' (Σ' & HA3 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk').
      cbv beta iota. cbv beta in Hcr'. cbn [fst] in Hcr', Hlk'. unfold cr_back in Hcr'.
      destruct (asta_eq RT Σ' _ _ cf' HA3) as (ms2 & [Hpost2 _] & _).
      destruct Hpost2 as (u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                          _ & _ & _ & _ & _ & HR2).
      destruct HR2 as (((_ & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr01 & Hd2 & Hxp2 & Hxp2' & Hsz2 & _
                       & _ & Hs02 & Hsz02 & _).
      cbn [fst snd] in Hf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hused2, Hr01, Hd2, Hxp2, Hxp2', Hsz2, Hs02, Hsz02.
      pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 _] Hok2]. destruct (Hok2 g2 eq_refl) as [Hgok2 _].
      assert (Ug : gz_used g = x_pos (g_x g) + g_skip g).
      { unfold gz_used. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsee). reflexivity. }
      assert (Hw2 : w_okA g g2).
      { eapply (w_ok_backA g (set_msg None (set_err e' (set_have h' g))) g2); [exact Hw1 | exact Hfresh2 | exact Hmsg2 | exact Hout2 | exact Hwb2 | | exact Hxp2
                                     | exact (fun _ H => False_ind _ (H Hs02))].
        rewrite Ug. exact Hused2. }
      assert (Hszk2 : sz_keep (Some g) (Some g2)).
      { destruct Hwb2 as (Emd2 & _ & _). apply sz_keep_of; [exact Emd2 | exact Hsz2 | exact Hsz02 | exact Hxp2]. }
      assert (Eself2 : addr (g_self g2) = addr (g_self g)).
      { cbn in Hfile2. first [exact Hfile2 | (symmetry; exact Hfile2)]. }
      assert (Hlk01 : live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (owned (Some (set_msg None (set_err e' (set_have h' g)))))).
      { apply (live_keep_perm_l _ _ _ _ _ _ (sp_owned_perm g)).
        apply (live_keep_perm_r _ _ _ _ _ _ (Permutation_sym (sp_owned_perm (set_msg None (set_err e' (set_have h' g)))))). exact Hlk1. }
      pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans3 & Lmono3 & Labove3 & _ & _).
      assert (HXo : forall y : Z, bv_unsigned sp + -80 <= y < bv_unsigned sp -> outside ERRNO_IV y).
      { intros y Hy. unfold ERRNO_IV, TP_A. cbn [outside].
        split; [|exact I]. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia. }
      destruct (r1 =? -1) eqn:Er1.
      * (* gz_zero failed: the handle's err *)
        apply Z.eqb_eq in Er1. subst r1. rewrite gret_mret.
        assert (He1 : - 2 ^ 31 <= g_err g2 < 2 ^ 31) by (clear - Hgok2; gz_ok_parts Hgok2; unfold in_int in *; lia).
        apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
                 (spost Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                    (Some g2, g_err g2) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA3)).
        -- intros ms3 [Hpost3 Haft3].
           destruct Hpost3 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                               -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
           destruct Haft3 as (HART3 & Hmi3 & Hstk3). rewrite Esp80 in Hstk3. cbn [ms_mem] in HART3, Hmi3, Hstk3.
           destruct HR3 as (((He0 & Hf3) & _) & Hr3rest). cbn [fst snd] in He0, Hf3. subst e0.
           assert (Herr3 : errno_cellA m3) by (repeat match type of Hr3rest with _ /\ ?B => let X := fresh in destruct Hr3rest as [X Hr3rest] end; exact Hr3rest).
           pose proof Henv3 as (Henv3' & Htp3 & Hlive3 & Hcl3 & Hcf3 & Hbd3).
           replace (ret_pc (wz 0x9b2e4)) with (wz 0x9b2e4) by (apply bv_eq; vm_compute; reflexivity).
           assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7)).
           { apply (rw_cells_agree bsegs mE m3 _ _ FRE). intros y1 Hy1.
             eapply Labove3; [exact Hfr3| rewrite Esp80; lia| apply HXo; unfold sp_frame in Hy1;
               cbn [cells_size csize Nat.add Z.of_nat] in Hy1; lia]. }
           assert (Hfr13 : frame c s s' m m3 sp ERRNO_IV).
           { exact (Ltrans3 _ _ _ _ _ _ _ _ _ HfrX (Lmono3 _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3 ltac:(rewrite Esp80; lia)
                                                     (fun y2 Hy2 => Hy2))). }
           pose proof Hf3 as Hf3c. destruct Hf3c as [[_ Hrel3] _].
           destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 &
                              ao3 & pad03 & pad13 & p13 & p23 & Hhead3 & _).
           assert (INA3 : In (addr (g_self g), 248) (rt_live RT Σ')).
           { rewrite Forall_forall in Hlive3. pose proof (Hlive3 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
             rewrite Eself2 in X. exact X. }
           eapply evt_cut; [apply (sp_wzret (addr (g_self g)) Hnz (-1)); right; reflexivity|].
           intros ms4 ->.
           eapply evt_cut.
           { eapply (sp_werr RT AF (addr (g_self g))).
             all: first [exact Hnz | exact HA8 | exact HAh | exact HART3 | exact INA3 | (left; reflexivity)
                        | exact Hhead3 | exact He1 | exact Hmi3]. }
           intros ms5 ->.
           eapply (sp_exit addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames Hlaws
                     RT (Some g) (addr (g_self g)) (Some g2, g_err g2) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                     s11 c s s' m m3 lo).
           all: first [exact Henv0 | exact Henv3' | exact Htp3 | exact Hlive3 | exact Hcl3 | exact Hcf3 | exact Hbd3
                      | exact Hfr13 | exact FR3 | exact HART3 | exact Hmi3 | exact Hstk3 | exact Hszk2 | exact Hfc3
                      | exact Herr3
                      | (clear - Hlo Hstk_rt; unfold RT_STACK in *; lia) | exact Hsp63 | idtac].
           unfold GzContracts.res_api, GzContracts.res_file. cbn [fst snd].
           split; [split; [rewrite gzw_wz; reflexivity| exact Hf3]|].
           split; [lia|]. split; [exact (w_ok_stepA g g2 Hw2) | exact (proj1 Hw2)].
        -- intros c'' Hc''. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' Hc'') as [HA4 _].
           exists Σ'. split; [exact HA4| split; [rewrite Hfr'; exact Hfre|]].
           split.
           { cbn [fst]. pose proof Hwb2 as (Emd2 & _). erewrite cr_backo_write by exact (eq_trans Emd2 Hmw).
             unfold cr_back.
             assert (Ez1 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) (set_msg None (set_err e' (set_have h' g))) = cr_zeroa C KC phi PHI0 (cr_of FGz_init) g)
               by (destruct g; reflexivity).
             rewrite Ez1 in Hcr'. rewrite cr_zeroa_counted in Hcr'
               by (unfold gz_skp; replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsee);
                   reflexivity).
             erewrite cr_flusho_write by exact Hmw. unfold cr_flusha.
             pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri). lia. }
           split; [rewrite Hsp0'; exact Hsp01|]. split; [rewrite Hvsh'; exact Hvs1|]. split; [lia|].
           exact (live_keep_trans _ _ _ _ _ _ _ Hlk01 Hlk').
      * (* gz_zero done: the size test with its handle *)
        apply Z.eqb_neq in Er1.
        destruct Hr01 as [E0|E1]; [| exfalso; exact (Er1 E1)]. subst r1.
        assert (Hskp2 : gz_skp g2 = 0).
        { destruct (Hxp2' eq_refl) as [_ Es2]. apply gz_skp_skip0. exact Es2. }
        rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
        eapply implMA_mono.
        { eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf') _
                    (sp_at80 g g2 level strategy s s' m c lo Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                    cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA3)).
          - intros ms3 [Hpost3 Haft3].
            destruct Hpost3 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                                -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
            destruct Haft3 as (HART3 & Hmi3 & Hstk3). rewrite Esp80 in Hstk3. cbn [ms_mem] in HART3, Hmi3, Hstk3.
            destruct HR3 as (((He0 & Hf3) & _) & Hr3rest). cbn [fst snd] in He0, Hf3. subst e0.
            assert (Herr3 : errno_cellA m3) by (repeat match type of Hr3rest with _ /\ ?B => let X := fresh in destruct Hr3rest as [X Hr3rest] end; exact Hr3rest).
            replace (ret_pc (wz 0x9b2e4)) with (wz 0x9b2e4) by (apply bv_eq; vm_compute; reflexivity).
            assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (sp_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7)).
            { apply (rw_cells_agree bsegs mE m3 _ _ FRE). intros y1 Hy1.
              eapply Labove3; [exact Hfr3| rewrite Esp80; lia| apply HXo; unfold sp_frame in Hy1;
               cbn [cells_size csize Nat.add Z.of_nat] in Hy1; lia]. }
            assert (Hfr13 : frame c s s' m m3 sp ERRNO_IV).
            { exact (Ltrans3 _ _ _ _ _ _ _ _ _ HfrX (Lmono3 _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3 ltac:(rewrite Esp80; lia)
                                                      (fun y2 Hy2 => Hy2))). }
            eapply evt_mono; [apply (sp_wzret (addr (g_self g)) Hnz 0); left; reflexivity|].
            intros ms4 ->. unfold sp_at80. do 19 eexists. split; [reflexivity|].
            split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr13|]. split; [exact Hf3|].
            split; [exact HART3|]. split; [exact Hmi3|]. split; [exact Hstk3|]. split; [exact FR3|].
            split; [exact Hw2|]. split; [rewrite Hd2; exact Hdir0|]. split; [exact Hskp2|].
            split; [exact Eself2|]. split; [exact Hszk2| exact Herr3].
          - intros ms4 c4 Hat4 HA4.
            refine (sp_buf g g2 level strategy s s' m c lo Σ Σ' (fun _ => True) (cfg_model cf') c4 ra sp gp tp s0 s1 s2
                      s3 s4 s5 s6 s7 s8 s9 s10 s11 ms4 Hlv Hst Hlo Hsp Hcall Hceil Hfk Hcr Hlvr fdfs_only_true
                      mat_stable_true (Hwok g eq_refl Hmw) Hat4 _ HA4).
            split; [rewrite Hfr'; exact Hfre|].
            split.
            { assert (Ez1 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) (set_msg None (set_err e' (set_have h' g))) = cr_zeroa C KC phi PHI0 (cr_of FGz_init) g)
                by (destruct g; reflexivity).
              rewrite Ez1 in Hcr'. rewrite cr_zeroa_counted in Hcr'
                by (unfold gz_skp; replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsee);
                    reflexivity).
              erewrite cr_flusho_write by exact Hmw. unfold cr_flusha.
              pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri). lia. }
            split; [rewrite Hsp0'; exact Hsp01|]. split; [rewrite Hvsh'; exact Hvs1|]. split; [lia|].
            exact (live_keep_trans _ _ _ _ _ _ _ Hlk01 Hlk'). }
        intros r s'' c'' HQ.
        exact (sp_outer g level strategy s m c lo Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s'' c'' Henv0
                 Hlv Hst Hcall Hlo HQ).
  Unshelve. all: exact 0.
Qed.

End Main.
