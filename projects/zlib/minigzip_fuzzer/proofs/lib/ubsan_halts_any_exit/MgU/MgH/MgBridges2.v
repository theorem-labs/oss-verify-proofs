(** * MgH.MgBridges2 — minigzip S2 (       ): the callee shapes the top holds as Section hypotheses (MgCallees,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    MgCallees2, MgCallees3), discharged from        's machine-level statements (MgS, tree       ).  MgBridges holds
    the 12:50Z bridges of the older shapes (mgc_fwrite, mgc_fclose_w) and their helpers.

    bcmp:        's [mg_bcmp_spec] (MgS/MgU.MgS.Bcmp.v 81fcdeee, musl's bcmp = memcmp) touches no memory ([munch []]), so
    the env and an empty frame come from [law_own_write]; the result word is the model's [r]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITree ITreeLeaf
  MonadX Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesOW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Lock.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FwriteL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FcloseL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Bcmp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioReadF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FcloseR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FcloseRL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Ferror.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FerrorL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Strcmp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Unlink.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FreadL.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Perror.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgBridges.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Br2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** bcmp needs no stack. *)
Lemma mgc_bcmp_ok : mgc_bcmp 0.
Proof.
  intros P1 P2 bs1 bs2 s0 Hlen. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & B1 & B2 & HP1 & HP1' & HP2 & HP2' & -> & -> & ->) Hlo Hsp Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  apply implM_ret.
  eapply evt_mono; [exact (mg_bcmp_spec ra sp gp tp t0 t1 t2 r0 r1 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4
                             t5 t6 F fc m P1 P2 bs1 bs2 B1 B2 Hlen HP1 HP1' HP2 HP2' (Lmi _ _ _ _ _ _ _ Henv))|].
  intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & RES).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of gaddr ([] : list (gptr * Z))) m m')
    by (apply (munch_weaken [] _ m m'); [intros x _; exact I| exact MU]).
  destruct (Lown c s m m' [] sp tp lo Henv MUo WM MI') as [Henv' Hfr].
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|].
  exists (bv_unsigned b0). split; [symmetry; apply Z_to_bv_bv_unsigned|].
  destruct RES as [[E Eb]|[E Eb]]; split; intros H.
  - exact E.
  - rewrite Eb. reflexivity.
  - exfalso. exact (Eb H).
  - exfalso. exact (E H).
Qed.

(** fwrite on a write FILE at any lock word [lk] with [lock_okH]:        's [fwriteL_proof] (MgS/MgU.MgS.FwriteL.v
    f359c8f6), as [mgc_fwrite_ok] does at lock -1. *)
Theorem mgc_fwriteL_ok : mgc_fwriteL.
Proof.
  intros f Bf bs st0 lk Hwr Hfd Hlen. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hwf & Hlk & Hbytes & Hcl & HB0 & -> & -> & -> & ->). subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as HFimg.
  change (gaddr (mf_ptr f)) with (mf_addr f) in *. unfold FILE_BLOCK in *.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henv Hcl) as Hsep. cbn [mf_blk fp_of map] in Hsep.
  apply Forall_cons_iff in Hsep. destruct Hsep as [Hsep _]. cbn [fst snd] in Hsep.
  change (gaddr (mf_ptr f)) with (mf_addr f) in Hsep. unfold FILE_BLOCK in Hsep.
  assert (Hzl : 0 <= zlen bs) by (unfold zlen; lia).
  pose proof (gclientW_out _ _ _ _ _ _ _ _ _ Henv Hcl Hzl) as Hout.
  pose proof (gclientW_hi _ _ _ _ _ _ _ _ _ Henv Hcl) as Hhi.
  pose proof Hbytes as (HA0 & HAl & _). unfold to_bytes in HAl. rewrite length_map in HAl.
  pose proof (fwriteL_proof ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz 1) (wz (zlen bs)) (wz (mf_addr f)) a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s f (mf_addr f) (mf_fd f) lk bs Bf lo rr_guard
                eq_refl Hwf ltac:(rewrite NTP; exact Hlk) Hfd Hst Hlo ltac:(lia) HF0 HFlo HFimg NTP
                (genvW_ssp _ _ _ _ _ _ _ Henv) Hmi Hbytes
                ltac:(lia) ltac:(unfold zlen; lia)
                ltac:(right; split; lia) Hlen eq_refl eq_refl eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & Ems & MU & WM & MI'
                     & ST' & SSP' & Ep & Er & Hwf' & Hlk').
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of gaddr (mf_blk f)) m m').
  { apply (munch_weaken [(bv_unsigned sp - FWRITE_STACK, bv_unsigned sp); (mf_addr f, mf_addr f + 1264)]); [| exact MU].
    intros x Hx. cbn [mf_blk fp_of map outside fst snd] in *. change (gaddr (mf_ptr f)) with (mf_addr f) in Hx.
    unfold FILE_BLOCK in Hx. destruct Hx as (H1 & H2 & _). split; [lia| split; [lia| exact I]]. }
  destruct (Lown c s m m' (mf_blk f) sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  pose proof (kR_fwrite f bs s r s' Hleaf) as Hrk.
  unfold gz_post. exists u0, u1, u2, (wz (fst r)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|].
  split; [exact (genvW_p c s s' m' _ sp tp lo Ep Henv')|].
  split; [exact (gframeW_state c s s' m m' sp [] Hfr' Ep Hrk)|].
  split; [apply keeps_nil|].
  split; [reflexivity|]. split; [exact (fwrite_res f bs s r s' Hleaf)|]. split; [exact Er|].
  split; [exact Hwf'| exact Hrk].
Qed.

(** fclose on a write FILE at any lock word [lk] with [lock_okH]:        's [fcloseL_proof] (MgS/MgU.MgS.FcloseL.v
    807c9838), as [mgc_fclose_w_ok] does at lock -1. *)
Theorem mgc_fclose_wL_ok : mgc_fclose_wL.
Proof.
  intros f st0 lk Hwr Hfd. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hwf & Hlk & Hrb & Hofl & ->). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. unfold mf_blk, oblocks in HR. cbn [map app] in HR.
  unfold mf_addr in Hwf, Hlk, Hrb, Hofl |- *.
  destruct (mf_ptr f) as [bp Fp] eqn:Ep. unfold oblock in HR. cbn [fst snd gaddr] in *.
  unfold GLOBALS_TOP in Hgt.
  pose proof (fcloseL_proof ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m s f bp Fp (mf_fd f) lk (cl_LB c) lo (cl_B c) errv Ep eq_refl Hwr Hwf
                ltac:(rewrite Htp; exact Hlk) Hfd HR Hrb Hofl
                Hax HspB Hst Hac ltac:(lia) Hlo Herrno Htp Hmi eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & MI' & ST'
                     & Herr' & Hax' & HR' & Hofl' & Hpres & Hfa & Hso & Hr).
  pose proof (kR_fclose f s r s' Hleaf) as Hrk.
  assert (Hagr : forall a, (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) -> ~ ralloc_static a -> ~ (OFL_HEAD <= a < OFL_HEAD + 8) ->
            m' (wa a) = m (wa a)).
  { intros a H1 H2 H3. apply (Hpres a ltac:(lia)); [right; left; split; [exact H1| exact H2]|].
    cbn [outside]. split; [exact H3| exact I]. }
  unfold gz_post. exists u0, u1, u2, (wz r), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|].
  split.
  - apply genvW_genv. split.
    + unfold genv. rewrite gclean_p. cbn [oblocks map app].
      refine (conj HR' (conj _ (conj Hax' (conj HspB (conj HB62 (conj ST' (conj HloS (conj Hac (conj _
        (conj (ex_intro _ ev Herr') (conj Htp (conj MI' (conj (gfd_ok_gclean s') H47))))))))))))); [| unfold GLOBALS_TOP; lia].
      intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. unfold bv_modulus in Ra. cbn in Ra.
      rewrite <- (wa_unsigned_id a). rewrite Hagr; [rewrite wa_unsigned_id; exact (Hrel a Ha)| | |];
        unfold RELRO_LO, RELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, OFL_HEAD in *; lia.
    + unfold loc_cell in *. apply (rw_cells_agree usegs m m' _ _ Hloc). cbn [cells_size csize Nat.add].
      intros x Hx. pose proof (bv_unsigned_in_range 64 x) as Rx. unfold bv_modulus in Rx. cbn in Rx.
      rewrite <- (wa_unsigned_id x). apply Hagr;
        unfold LOCALE_CELL, RATP, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, OFL_HEAD in *; lia.
  - split.
    + apply gframeW_gframe. split; [| exact Hrk]. split.
      * intros a Ha Hk Ho. exact (Hpres a Ha (gkept_rclient c _ a Hk) Ho).
      * rewrite !gclean_p. split; [exact Hso| split; [exact Hfa| apply ghost_keep_gclean]].
    + split; [apply keeps_nil|]. split; [reflexivity|]. split; [exact Hr|]. split; [exact Hofl'| exact Hrk].
Qed.

(** The heap shape (       's fopen / fclose posts): RHEAP at the new owned list, every client byte outside [X]
    kept ([rpres_but]), the stack, errno, the aux cell and mem_inv after, the process facts the frame keeps; then the
    env at the new owned list and the frame at [X]. *)
Lemma bridge_heap : forall (c : gcl) (s s' : GSt) (m m' : mem) (O O' : list (gptr * Z)) (sp tp : word) (lo : Z)
    (X : list (Z * Z)),
  genvW c s m O sp tp lo ->
  RHEAP (gs_p s') (oblocks O' ++ cl_LB c) m' ->
  rpres_but (cl_LB c) (bv_unsigned sp) X m m' ->
  (forall a, RELRO_LO <= a < RELRO_HI -> outside X a) ->
  (forall a, LOCALE_CELL <= a < LOCALE_CELL + 8 -> outside X a) ->
  rauxv_ok m' (cl_B c) -> stk usegs m' lo (bv_unsigned sp) ->
  (exists ev : word, rw_cells usegs m' (errno_addr tp) [C4 ev]) -> mem_inv usegs m' ->
  ps_fa (gs_p s') = ps_fa (gs_p s) -> ps_so (gs_p s') = ps_so (gs_p s) -> rd_keepW s s' ->
  genvW c s' m' O' sp tp lo /\ gframeW c s s' m m' sp X.
Proof.
  intros c s s' m m' O O' sp tp lo X Henv HR' Hpres HXr HXl Hax' ST' Herr' MI' Hfa Hso Hrk.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & _ & Htp & Hmi & Hgfd & H47) Hloc].
  assert (Hagr : forall a, (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) -> ~ ralloc_static a -> outside X a -> m' (wa a) = m (wa a)).
  { intros a H1 H2 H3. exact (proj1 (Hpres a ltac:(lia) ltac:(right; left; split; [exact H1| exact H2]) H3)). }
  split.
  - apply genvW_genv. split.
    + unfold genv. rewrite gclean_p.
      refine (conj HR' (conj _ (conj Hax' (conj HspB (conj HB62 (conj ST' (conj HloS (conj Hac (conj Hgt
        (conj Herr' (conj Htp (conj MI' (conj (gfd_ok_gclean s') H47))))))))))))).
      intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. unfold bv_modulus in Ra. cbn in Ra.
      rewrite <- (wa_unsigned_id a). rewrite Hagr; [rewrite wa_unsigned_id; exact (Hrel a Ha)| | | apply HXr; exact Ha];
        unfold RELRO_LO, RELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; lia.
    + unfold loc_cell in *. apply (rw_cells_agree usegs m m' _ _ Hloc). cbn [cells_size csize Nat.add].
      intros x Hx. pose proof (bv_unsigned_in_range 64 x) as Rx. unfold bv_modulus in Rx. cbn in Rx.
      rewrite <- (wa_unsigned_id x). apply Hagr; [| | apply HXl];
        unfold LOCALE_CELL, RATP, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; lia.
  - apply gframeW_gframe. split; [| exact Hrk]. split.
    + intros a Ha Hk Ho. exact (Hpres a Ha (gkept_rclient c _ a Hk) Ho).
    + rewrite !gclean_p. split; [exact Hso| split; [exact Hfa| apply ghost_keep_gclean]].
Qed.

(** A sys node's leaf: the state is kept, the value is one the decoder gives. *)
Lemma tleaf_msysG : forall {A} n (dec : resp -> option A) (s : GSt) a s',
  tleaf (msys n dec s) (Ok (a, s')) -> s' = s /\ exists rsp, dec rsp = Some a.
Proof.
  intros A n dec s a s' H. unfold msys, enode in H. cbn [tleaf] in H. destruct H as [rsp H].
  destruct (dec rsp) as [a0|] eqn:E; cbn in H; [| discriminate H].
  injection H as Ea Es. subst. split; [reflexivity| exists rsp; exact E].
Qed.

(** open keeps every fd that reads a held file reading it (GzBridgesOW's [open_rd_keepW] at each leaf). *)
Lemma kR_openW : forall path fl mode, keepsM rd_keepW (g_sys_openW path fl mode).
Proof.
  intros path fl mode s v s' H. unfold g_sys_openW in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([s0 s1] & H1 & H2). cbn in H1. injection H1 as <- <-.
  cbn [fst snd] in H2. cbv zeta in H2.
  destruct (open_guardW _ _ _) eqn:G; [cbn in H2; discriminate H2|].
  unfold mbind at 1 in H2. apply tleaf_ebind in H2. destruct H2 as ([v0 s2] & H3 & H4). cbn [fst snd] in H4.
  apply tleaf_msysG in H3. destruct H3 as [-> [rsp Hd]].
  destruct (dec_open_g_Some _ _ _ _ Hd) as [_ Hv].
  destruct (0 <=? v0) eqn:E0.
  - apply Z.leb_le in E0. destruct Hv as [Hv | (Ev & OK & Free)]; [lia|].
    unfold mbind at 1 in H4. apply tleaf_ebind in H4. destruct H4 as ([u s3] & H5 & H6). cbn in H5.
    injection H5 as _ <-. cbn in H6. injection H6 as _ <-.
    rewrite Ev. exact (open_rd_keepW _ _ s G OK Free).
  - cbn in H4. injection H4 as _ <-. apply rd_keepW_refl.
Qed.

Lemma kR_fopen : forall path wr, keepsM rd_keepW (mg_fopen path wr).
Proof.
  intros path wr. unfold mg_fopen. apply kR_bind; [apply kR_openW|]. intros fd.
  destruct (fd <? 0); [apply kR_ret|].
  apply kR_bind.
  - unfold mg_fdopen, g_malloc. apply kR_bind; [apply kR_bind; [apply kR_lift|]|].
    + intros [b|]; [| apply kR_ret]. unfold pick_z. apply kR_bind; [| intros; apply kR_ret].
      apply kR_bind; [apply (keepsM_pick rd_keepW rd_keepW_refl)| intros; apply kR_ret].
    + intros [p|]; [| apply kR_ret]. apply kR_bind; [| intros; apply kR_ret].
      destruct wr; [| apply kR_ret]. apply kR_bind; [| intros r; destruct (r =? 0); [apply kR_unr| apply kR_ret]].
      unfold g_sys_ioctlFW. apply kR_bind; [apply (keepsM_get rd_keepW rd_keepW_refl)|]. intros s.
      destruct (fd_rangeb fd); [apply kR_sys| apply kR_unr].
  - intros [p|]; [apply kR_ret|]. apply kR_bind; [apply kR_close|]. intros _. unfold pick_z.
    apply kR_bind; [apply kR_bind; [apply (keepsM_pick rd_keepW rd_keepW_refl)| intros; apply kR_ret]|].
    intros; apply kR_ret.
Qed.

(** errno as the walks read it: the 4-byte cell at the thread's errno address. *)
Definition errno_isC (m : mem) (e : Z) : Prop :=
  exists ev : word, rw_cells usegs m (errno_addr (wz RATP)) [C4 ev] /\ ev32 ev = e.

Lemma rpres_but_weaken : forall LB SP W W' m m', rpres_but LB SP W m m' -> (forall a, outside W' a -> outside W a) ->
  rpres_but LB SP W' m m'.
Proof. intros LB SP W W' m m' H HW a Ha Hc Ho. exact (H a Ha Hc (HW a Ho)). Qed.

Lemma oblocks_blk : forall f, oblocks (mf_blk f) = [(fst (mf_ptr f), gaddr (mf_ptr f), FILE_BLOCK)].
Proof. intros f. unfold mf_blk, oblocks. destruct (mf_ptr f) as [bp Fp]. reflexivity. Qed.

(** A rodata C string with its slack, as        's fopen statement reads a path. *)
Lemma ro_path_at : forall m P path, mem_inv usegs m -> ro_str P path -> ro_slack P path ->
  exists sl, bytes_at usegs m P (bytes_of path ++ Z_to_bv 8 0 :: sl)
             /\ (- (P + Z.of_nat (length (bytes_of path)) + 1)) mod 8 <= Z.of_nat (length sl)
             /\ 1 <= P /\ P + Z.of_nat (length (bytes_of path)) + 1 + Z.of_nat (length sl) <= (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z)
             /\ ~ In (Z_to_bv 8 0) (bytes_of path).
Proof.
  intros m P path Hmi (Hro & Hnz) (sl & Hsl & Hpad & HP1 & HPt).
  assert (Lb : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  exists sl. rewrite Lb. unfold zlen in *. split; [| split; [exact Hpad| split; [exact HP1| split; [exact HPt|]]]].
  - replace (bytes_of path ++ Z_to_bv 8 0 :: sl) with ((bytes_of path ++ [Z_to_bv 8 0]) ++ sl)
      by (rewrite <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split.
    + replace (bytes_of path ++ [Z_to_bv 8 0]) with (to_bytes (path ++ [0]))
        by (unfold to_bytes, bytes_of; rewrite map_app; reflexivity).
      apply (ro_bytes_at usegs m P _ Hmi); [lia| unfold to_bytes; rewrite length_map, length_app; cbn [length]; lia|].
      exact Hro.
    + rewrite length_app, Lb. cbn [length].
      replace (P + Z.of_nat (length path + 1)) with (P + Z.of_nat (length path) + 1) by lia.
      apply (ro_bytes_at usegs m _ _ Hmi); [lia| lia| exact Hsl].
  - intros Hin. unfold bytes_of in Hin. apply in_map_iff in Hin as (x & Ex & Hx).
    rewrite Forall_forall in Hnz. specialize (Hnz x Hx).
    apply (f_equal (@bv_unsigned 8)) in Ex. rewrite !Z_to_bv_unsigned in Ex. unfold bv_wrap in Ex.
    change (bv_modulus 8) with 256 in Ex. rewrite Z.mod_small in Ex by lia. rewrite Zmod_0_l in Ex. lia.
Qed.

(** The mode string "w" at STR_W in rodata, with the slack to the end of its NUL's word.
    zlib 1.4 (      , 2026-11-12): the three mode strings moved in the 1.4 image, so their slacks changed ("w" at
    0x10718: 6 bytes; 1.3.1: the 2 bytes "in"); each slack is now read off the image ([MgGzu.rom_take]). *)
Lemma ro_mode_w : ro_bytes usegs STR_W (MODE_W ++ Z_to_bv 8 0 :: rom_take (STR_W + 2) 6).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

(** fopen(P, "w") with a rodata path:        's [fopen_proof] (MgS/MgU.MgS.Fopen.v); the heap-shape bridge. *)
Theorem mgc_fopen_w_ro_ok : mgc_fopen_w_ro errno_isC FOPEN_STACK.
Proof.
  intros path P st0 Hpl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hstr & Hslk & -> & -> & Hofl). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. cbn [oblocks map app] in HR.
  unfold GLOBALS_TOP in Hgt.
  destruct (ro_path_at m P path Hmi Hstr Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
  pose proof (fopen_proof ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz STR_W) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m s (cl_LB c) lo (cl_B c) errv true STR_W MODE_W
                (rom_take (STR_W + 2) 6) P (bytes_of path) sl (sealZ path)
                HR Hax HspB Hst Hac ltac:(lia) Hlo Herrno Htp Hmi (genvW_ssp _ _ _ _ _ _ _ Henv) ro_mode_w
                ltac:(left; reflexivity) ltac:(vm_compute; discriminate) ltac:(unfold STR_W; lia)
                ltac:(rewrite rom_take_length; unfold STR_W, MODE_W; cbn [length]; lia) Hofl HPb Hnn Hpad HP1
                ltac:(left; lia)
                (bytes_of_sealZ path) eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & MI' & ST'
                     & Herr' & Hax' & Hfa & Hso & Hr).
  pose proof (kR_fopen (sealZ path) true s r s' Hleaf) as Hrk.
  assert (HXr : forall a, RELRO_LO <= a < RELRO_HI -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RELRO_LO, RELRO_HI in *. cbn [outside app].
    repeat split; lia. }
  assert (HXl : forall a, LOCALE_CELL <= a < LOCALE_CELL + 8 -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, LOCALE_CELL, RATP in *. cbn [outside app].
    repeat split; lia. }
  assert (HW' : forall a, outside (OFL_IV ++ ERRNO_IV) a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV in Ha. cbn [outside app] in Ha |- *. tauto. }
  unfold gz_post. exists u0, u1, u2, (wz (match r with inl f => gaddr (mf_ptr f) | inr _ => 0 end)), b1, b2, b3, b4,
    b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|].
  destruct r as [f|e].
  - destruct Hr as (Hwr & Hmb & Heof & Hfd & HR' & Hrb & Hofl' & Hpres & lk & junk & Hlk & Hcells & Hjunk).
    destruct (bridge_heap c s s' m m' [] (mf_blk f) sp tp lo (OFL_IV ++ ERRNO_IV) Henv
                ltac:(rewrite oblocks_blk; exact HR') (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST'
                ltac:(exists ev; exact Herr') MI' Hfa Hso Hrk) as [Henv' Hfr].
    pose proof (gW_owned_align _ _ _ _ _ _ _ Henv') as Hal. cbn [mf_blk fp_of map] in Hal.
    apply Forall_cons_iff in Hal. destruct Hal as [Hal _]. cbn [fst] in Hal.
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [exact Hwr|]. split; [exact Hmb|]. split; [lia|]. split; [exact Hrb|].
    split; [exact Hofl'|]. split; [change (mf_addr f) with (gaddr (mf_ptr f)); lia|].
    exists lk. split; [exact Hlk|]. left. split; [reflexivity|]. split; [exact Hcells| exists junk; exact Hjunk].
  - destruct Hr as (Hev & HR' & Hofl' & Hpres).
    destruct (bridge_heap c s s' m m' [] [] sp tp lo (OFL_IV ++ ERRNO_IV) Henv HR'
                (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST' ltac:(exists ev; exact Herr') MI' Hfa Hso
                Hrk) as [Henv' Hfr].
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [exists ev; rewrite <- Htp; split; [exact Herr'| exact Hev]| exact Hofl'].
Qed.

(** A C string in memory with its slack, as        's fopen statement reads a path. *)
Lemma path_bytes_at : forall m P path sl, bytes_at usegs m P (to_bytes (path ++ [0])) ->
  bytes_at usegs m (P + zlen path + 1) sl -> bytes_at usegs m P (bytes_of path ++ Z_to_bv 8 0 :: sl).
Proof.
  intros m P path sl H1 H2.
  replace (bytes_of path ++ Z_to_bv 8 0 :: sl) with (to_bytes (path ++ [0]) ++ sl)
    by (unfold to_bytes, bytes_of; rewrite map_app, <- app_assoc; reflexivity).
  apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact H1|].
  unfold to_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen in H2.
  replace (P + Z.of_nat (length path + 1)) with (P + Z.of_nat (length path) + 1) by lia. exact H2.
Qed.

Lemma no_nul_bytesZ : forall path, Forall (fun c => 0 < c < 256) path -> ~ In (Z_to_bv 8 0) (bytes_of path).
Proof.
  intros path Hnz Hin. unfold bytes_of in Hin. apply in_map_iff in Hin as (x & Ex & Hx).
  rewrite Forall_forall in Hnz. specialize (Hnz x Hx).
  apply (f_equal (@bv_unsigned 8)) in Ex. rewrite !Z_to_bv_unsigned in Ex. unfold bv_wrap in Ex.
  change (bv_modulus 8) with 256 in Ex. rewrite Z.mod_small in Ex by lia. rewrite Zmod_0_l in Ex. lia.
Qed.

(** The mode string "wb" at STR_WB in rodata, with its slack byte (read off the image). *)
Lemma ro_mode_wb : ro_bytes usegs STR_WB (MODE_WB ++ Z_to_bv 8 0 :: rom_take (STR_WB + 3) 1).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

(** fopen(P, "wb") with the path in the caller's frame:        's [fopen_proof]; the heap-shape bridge. *)
Theorem mgc_fopen_w_ok : mgc_fopen_w errno_isC FOPEN_STACK.
Proof.
  intros path P st0 Hpl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hb & Hnz & (sl & Hsl & Hpad0) & HspP & -> & -> & Hofl). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. cbn [oblocks map app] in HR.
  unfold GLOBALS_TOP in Hgt.
  pose proof (path_bytes_at m P path sl Hb Hsl) as HPb.
  assert (Lb : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  assert (Hpad : (- (P + Z.of_nat (length (bytes_of path)) + 1)) mod 8 <= Z.of_nat (length sl))
    by (rewrite Lb; unfold zlen in Hpad0; exact Hpad0).
  pose proof (fopen_proof ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz STR_WB) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m s (cl_LB c) lo (cl_B c) errv true STR_WB MODE_WB
                (rom_take (STR_WB + 3) 1) P (bytes_of path) sl (sealZ path)
                HR Hax HspB Hst Hac ltac:(lia) Hlo Herrno Htp Hmi (genvW_ssp _ _ _ _ _ _ _ Henv) ro_mode_wb
                ltac:(right; reflexivity) ltac:(vm_compute; discriminate) ltac:(unfold STR_WB; lia)
                ltac:(rewrite rom_take_length; unfold STR_WB, MODE_WB; cbn [length]; lia) Hofl HPb
                (no_nul_bytesZ path Hnz) Hpad
                ltac:(lia) ltac:(right; exact HspP) (bytes_of_sealZ path) eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & MI' & ST'
                     & Herr' & Hax' & Hfa & Hso & Hr).
  pose proof (kR_fopen (sealZ path) true s r s' Hleaf) as Hrk.
  assert (HXr : forall a, RELRO_LO <= a < RELRO_HI -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RELRO_LO, RELRO_HI in *. cbn [outside app].
    repeat split; lia. }
  assert (HXl : forall a, LOCALE_CELL <= a < LOCALE_CELL + 8 -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, LOCALE_CELL, RATP in *. cbn [outside app].
    repeat split; lia. }
  assert (HW' : forall a, outside (OFL_IV ++ ERRNO_IV) a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV in Ha. cbn [outside app] in Ha |- *. tauto. }
  unfold gz_post. exists u0, u1, u2, (wz (match r with inl f => gaddr (mf_ptr f) | inr _ => 0 end)), b1, b2, b3, b4,
    b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|].
  destruct r as [f|e].
  - destruct Hr as (Hwr & Hmb & Heof & Hfd & HR' & Hrb & Hofl' & Hpres & lk & junk & Hlk & Hcells & Hjunk).
    destruct (bridge_heap c s s' m m' [] (mf_blk f) sp tp lo (OFL_IV ++ ERRNO_IV) Henv
                ltac:(rewrite oblocks_blk; exact HR') (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST'
                ltac:(exists ev; exact Herr') MI' Hfa Hso Hrk) as [Henv' Hfr].
    pose proof (gW_owned_align _ _ _ _ _ _ _ Henv') as Hal. cbn [mf_blk fp_of map] in Hal.
    apply Forall_cons_iff in Hal. destruct Hal as [Hal _]. cbn [fst] in Hal.
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [exact Hwr|]. split; [exact Hmb|]. split; [lia|]. split; [exact Hrb|].
    split; [exact Hofl'|]. split; [change (mf_addr f) with (gaddr (mf_ptr f)); lia|].
    exists lk. split; [exact Hlk|]. left. split; [reflexivity|]. split; [exact Hcells| exists junk; exact Hjunk].
  - destruct Hr as (Hev & HR' & Hofl' & Hpres).
    destruct (bridge_heap c s s' m m' [] [] sp tp lo (OFL_IV ++ ERRNO_IV) Henv HR'
                (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST' ltac:(exists ev; exact Herr') MI' Hfa Hso
                Hrk) as [Henv' Hfr].
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [exists ev; rewrite <- Htp; split; [exact Herr'| exact Hev]| exact Hofl'].
Qed.

(** A read FILE as the walks hold it (road A):        's [rfile_st] at some lock word with [lock_okH]. *)
Definition rfC (m : mem) (f : mfile) : Prop :=
  exists lk, rfile_st m (mf_addr f) (mf_fd f) lk (mf_buf f) (mf_eof f) /\ lock_okH m (wz RATP) (mf_addr f) lk.

(** The mode string "rb" at STR_RB in rodata, with its four slack bytes (read off the image; at 1.3.1 its NUL ended
    on an 8-byte boundary). *)
Lemma ro_mode_rb : ro_bytes usegs STR_RB (MODE_RB ++ Z_to_bv 8 0 :: rom_take (STR_RB + 3) 4).
Proof. apply ro_chk_ok. vm_compute. reflexivity. Qed.

(** fopen(P, "rb") with a rodata path:        's [fopen_proof]; the heap-shape bridge; the FILE as [rfC]. *)
Theorem mgc_fopen_r_ok : mgc_fopen_r rfC errno_isC FOPEN_STACK.
Proof.
  intros path P st0 Hpl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hstr & Hslk & -> & -> & Hofl & Htid). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. cbn [oblocks map app] in HR.
  unfold GLOBALS_TOP in Hgt.
  destruct (ro_path_at m P path Hmi Hstr Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
  pose proof (fopen_proof ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz STR_RB) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m s (cl_LB c) lo (cl_B c) errv false STR_RB MODE_RB
                (rom_take (STR_RB + 3) 4) P (bytes_of path) sl (sealZ path)
                HR Hax HspB Hst Hac ltac:(lia) Hlo Herrno Htp Hmi (genvW_ssp _ _ _ _ _ _ _ Henv) ro_mode_rb
                eq_refl ltac:(vm_compute; discriminate) ltac:(unfold STR_RB; lia)
                ltac:(rewrite rom_take_length; unfold STR_RB, MODE_RB; cbn [length]; lia) Hofl HPb Hnn Hpad HP1
                ltac:(left; lia)
                (bytes_of_sealZ path) eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & MI' & ST'
                     & Herr' & Hax' & Hfa & Hso & Hr).
  pose proof (kR_fopen (sealZ path) false s r s' Hleaf) as Hrk.
  assert (HXr : forall a, RELRO_LO <= a < RELRO_HI -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RELRO_LO, RELRO_HI in *. cbn [outside app].
    repeat split; lia. }
  assert (HXl : forall a, LOCALE_CELL <= a < LOCALE_CELL + 8 -> outside (OFL_IV ++ ERRNO_IV) a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, LOCALE_CELL, RATP in *. cbn [outside app].
    repeat split; lia. }
  assert (HW' : forall a, outside (OFL_IV ++ ERRNO_IV) a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a).
  { intros a Ha. unfold OFL_IV, ERRNO_IV in Ha. cbn [outside app] in Ha |- *. tauto. }
  unfold gz_post. exists u0, u1, u2, (wz (match r with inl f => gaddr (mf_ptr f) | inr _ => 0 end)), b1, b2, b3, b4,
    b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|].
  destruct r as [f|e].
  - destruct Hr as (Hwr & Hmb & Heof & Hfd & HR' & Hrb & Hofl' & Hpres & lk & junk & Hlk & Hcells & Hjunk).
    destruct (bridge_heap c s s' m m' [] (mf_blk f) sp tp lo (OFL_IV ++ ERRNO_IV) Henv
                ltac:(rewrite oblocks_blk; exact HR') (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST'
                ltac:(exists ev; exact Herr') MI' Hfa Hso Hrk) as [Henv' Hfr].
    pose proof (gW_owned_align _ _ _ _ _ _ _ Henv') as Hal. cbn [mf_blk fp_of map] in Hal.
    apply Forall_cons_iff in Hal. destruct Hal as [Hal _]. cbn [fst] in Hal.
    assert (Htid' : tid_cell m').
    { apply (tid_cell_agree m m' Htid). apply (tid_agree_after _ _ _ m m' _ _ Hfr). intros a Ha.
      unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO, RATP in *. cbn [outside app]. repeat split; lia. }
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|].
    split.
    { exists lk. split.
      - rewrite Hmb, Heof. left. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Hcells| exists junk; exact Hjunk].
      - apply lock_okH_of; [exact Hlk| change (mf_addr f) with (gaddr (mf_ptr f)); lia| exact Htid']. }
    split; [exact Hwr|]. split; [exact Hmb|]. split; [lia|]. split; [exact Hrb| exact Hofl'].
  - destruct Hr as (Hev & HR' & Hofl' & Hpres).
    destruct (bridge_heap c s s' m m' [] [] sp tp lo (OFL_IV ++ ERRNO_IV) Henv HR'
                (rpres_but_weaken _ _ _ _ m m' Hpres HW') HXr HXl Hax' ST' ltac:(exists ev; exact Herr') MI' Hfa Hso
                Hrk) as [Henv' Hfr].
    split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [exists ev; rewrite <- Htp; split; [exact Herr'| exact Hev]| exact Hofl'].
Qed.

Lemma agree_on_subG : forall (m m' : mem) A n B k, agree_on m m' A n -> A <= B -> B + k <= A + n ->
  agree_on m m' B k.
Proof. intros m m' A n B k H H1 H2 x Hx. apply H. lia. Qed.

(** [rfC] is read through the FILE block and the tid cell only (the walks' [rf_agree]). *)
Lemma rf_agree_C : forall m m' f, rfC m f -> agree_on m m' (RATP - 168) 4 -> agree_on m m' (mf_addr f) FILE_BLOCK ->
  rfC m' f.
Proof.
  intros m m' f (lk & Hrf & Hlk) Ht Ha. exists lk. split.
  - unfold rfile_st in *. unfold FILE_BLOCK in Ha.
    destruct Hrf as [(Hb & He & Hc & junk & Hj) | (R & u & j1 & j2 & H1 & H2 & Hc & Hd)].
    + left. split; [exact Hb|]. split; [exact He|]. split.
      * apply (rw_cells_agree usegs m m' _ _ Hc). rewrite ffile_cells_size.
        apply (agree_on_subG m m' _ _ _ _ Ha); lia.
      * exists junk. apply (rw_cells_agree usegs m m' _ _ Hj). cbn [cells_size csize Nat.add].
        apply (agree_on_subG m m' _ _ _ _ Ha); lia.
    + right. unfold rfile_act. exists R, u, j1, j2. split; [exact H1|]. split; [exact H2|]. split.
      * apply (rw_cells_agree usegs m m' _ _ Hc). rewrite ffile_cells_size.
        apply (agree_on_subG m m' _ _ _ _ Ha); lia.
      * apply (rw_cells_agree usegs m m' _ _ Hd). cbn [cells_size csize Nat.add].
        apply (agree_on_subG m m' _ _ _ _ Ha); unfold zlen in *; lia.
  - unfold lock_okH in *. destruct Hlk as [->|(-> & Hal & tid & Htc & Htr)]; [left; reflexivity|].
    right. split; [reflexivity|]. split; [exact Hal|]. exists tid. split; [| exact Htr].
    assert (E : bv_unsigned (wz RATP) + -168 = RATP - 168) by (rewrite unsigned_lit by (unfold RATP; lia); lia).
    rewrite E in Htc |- *. apply (rw_cells_agree usegs m m' _ _ Htc). exact Ht.
Qed.

(** ferror on a read FILE:        's [ferrorL_proof] (MgS/MgU.MgS.FerrorL.v); it writes only its stack and one FILE word, so
    law_own_write gives the env and an empty frame back; not a model step. *)
Theorem mgc_ferror_ok : mgc_ferror rfC FERROR_STACK.
Proof.
  intros f. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv ((lk & Hrf & Hlk) & ->) Hlo Hsp Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as HFimg.
  change (gaddr (mf_ptr f)) with (mf_addr f) in *. unfold FILE_BLOCK in *.
  apply implM_ret.
  eapply evt_mono; [exact (ferrorL_proof ra sp gp tp t0 t1 t2 s0 s1 (wz (mf_addr f)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (mf_addr f) (mf_fd f) lk (mf_buf f) (mf_eof f) lo
                             Hrf ltac:(rewrite NTP; exact Hlk) HF0 HFlo HFimg ltac:(lia) NTP Hst Hlo Hmi eq_refl)|].
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & ST'
              & Hrf' & Hlk').
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of gaddr (mf_blk f)) m m').
  { apply (munch_weaken [(bv_unsigned sp - FERROR_STACK, bv_unsigned sp); (mf_addr f + 140, mf_addr f + 144)]);
      [| exact MU].
    intros x Hx. cbn [mf_blk fp_of map outside fst snd] in *. change (gaddr (mf_ptr f)) with (mf_addr f) in Hx.
    unfold FILE_BLOCK in Hx. destruct Hx as (H1 & H2 & _). split; [lia| split; [lia| exact I]]. }
  destruct (Lown c s m m' (mf_blk f) sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  exists u0, u1, u2, (wz 0), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr'|].
  split; [apply keeps_nil|]. split; [reflexivity|]. exists lk. split; [exact Hrf'| rewrite <- NTP; exact Hlk'].
Qed.

(** A byte the caller keeps lies above sp or below lo. *)
Lemma gkept_split : forall c s m O sp tp lo a, genvW c s m O sp tp lo -> gkept c (bv_unsigned sp) a ->
  bv_unsigned sp <= a \/ a < lo.
Proof.
  intros c s m O sp tp lo a E Hk. apply genvW_genv in E. destruct E as [E _].
  destruct Hk as [H|[(b & Hb & H1 & H2)|H]]; [left; exact H| right| right].
  - destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H3 & _).
    lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(** The munch shape (       's posts that list what they write): the written intervals client-writable for RHEAP,
    none at the env's own cells, none at a byte the caller keeps outside [X]; the stack, errno and the process part
    after; then the env and the frame at [X]. *)
Lemma bridge_munch : forall (c : gcl) (s s' : GSt) (m m' : mem) (O : list (gptr * Z)) (sp tp : word) (lo : Z)
    (W X : list (Z * Z)),
  genvW c s m O sp tp lo -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  Forall (rclient_write_ok (oblocks O ++ cl_LB c)) W ->
  (forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
              \/ LOCALE_CELL <= a < LOCALE_CELL + 8) -> outside W a) ->
  (forall a, gkept c (bv_unsigned sp) a -> outside X a -> outside W a) ->
  stk usegs m' lo (bv_unsigned sp) -> (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> rd_keepW s s' ->
  genvW c s' m' O sp tp lo /\ gframeW c s s' m m' sp X.
Proof.
  intros c s s' m m' O sp tp lo W X Henv MU WM MI' WOK OUT KEPT ST' ERR' Ep Hrk.
  apply genvW_genv in Henv. destruct Henv as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & _ & Htp & Hmi & Hgfd & H47).
  split.
  - apply genvW_genv. split.
    + apply (genv_munch_e c (gclean s) (gclean s') m m' O sp sp tp lo W E MU WM MI' WOK);
        [intros a Ha; apply OUT; tauto | exact ST' | lia | lia | exact ERR' | rewrite !gclean_p; exact Ep
        | apply ghost_keep_gclean].
    + unfold loc_cell in *. apply (rw_cells_agree usegs m m' _ _ Hloc). cbn [cells_size csize Nat.add].
      intros x Hx. apply MU. apply OUT. right; right; right. lia.
  - apply gframeW_gframe. split; [| exact Hrk]. split.
    + intros a Ha Hk Ho. split.
      * apply MU. rewrite wa_unsigned by lia. exact (KEPT a Hk Ho).
      * apply WM.
    + rewrite !gclean_p, Ep. split; [reflexivity| split; [reflexivity| apply ghost_keep_gclean]].
Qed.

(** GzBridgesRmW's [unlink_rd_keepW], word for word (that file's imports are not built in this twin). *)
Lemma unlink_rd_keepW_mg : forall p s, unlink_guardW s p false = false -> fs_under (gs_fs s) p = false ->
  rd_keepW s (set_ghost (gs_fds s) (unlink_fs (gs_fs s) p false) s).
Proof.
  (* #2049 (       m11): [rd_file] holds of every fd (an inode always has bytes; GzM/MReadG p6g3), so
     [rd_keepW] holds of every pair of ghosts *)
  intros p s G U fd0 H q off E. reflexivity.
Qed.

(** unlink keeps every fd that reads a held file reading it ([unlink_rd_keepW_mg] at each leaf). *)
Lemma kR_unlinkatW0 : forall path, keepsM rd_keepW (g_unlinkatW path 0).
Proof.
  intros path s v s' H. unfold g_unlinkatW in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([s0 s1] & H1 & H2). cbn in H1. injection H1 as <- <-.
  cbn [fst snd] in H2. cbv zeta in H2.
  replace (0 =? AT_REMOVEDIR) with false in H2 by (vm_compute; reflexivity).
  destruct (unlink_guardW _ _ _) eqn:G; [cbn in H2; discriminate H2|].
  unfold mbind at 1 in H2. apply tleaf_ebind in H2. destruct H2 as ([v0 s2] & H3 & H4). cbn [fst snd] in H4.
  apply tleaf_msysG in H3. destruct H3 as [-> [rsp Hd]].
  destruct (v0 =? 0) eqn:E0.
  - apply Z.eqb_eq in E0.
    unfold mbind at 1 in H4. apply tleaf_ebind in H4. destruct H4 as ([u s3] & H5 & H6). cbn in H5.
    injection H5 as _ <-. cbn in H6. injection H6 as _ <-.
    (* #2049 (       m11): [zero_ok v] is [v =? 0] (GzH/GzioNodes), and [rd_keepW] holds of every pair of
       ghosts ([rd_file] is true of every fd, GzM/MReadG p6g3) *)
    intros fd0 Hr q off Eq. reflexivity.
  - cbn in H4. injection H4 as _ <-. apply rd_keepW_refl.
Qed.

(** unlink of a rodata path:        's [unlink_proof] (MgS/MgU.MgS.Unlink.v); the munch shape (its stack and errno). *)
Theorem mgc_unlink_ok : mgc_unlink UNLINK_STACK.
Proof.
  intros path P st0 Hpl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & Hstr & Hslk & ->) Hlo Hsp Hfc. subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi0 & Hgfd
                      & H47) Hloc].
  unfold GLOBALS_TOP in Hgt.
  destruct (ro_path_at m P path Hmi Hstr Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
  pose proof (unlink_proof ra sp gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m s lo errv P (bytes_of path) sl (sealZ path)
                Hst ltac:(lia) Hlo Herrno Htp Hmi HPb Hnn Hpad HP1 ltac:(left; lia) (bytes_of_sealZ path) eq_refl) as HW.
  unfold mg_unlink.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & Ha0
                     & MU & WM & MI' & ST' & Herr' & Ep).
  pose proof (kR_unlinkatW0 (sealZ path) s r s' Hleaf) as Hrk.
  assert (Eerr : bv_unsigned tp + -164 = RERRNO)
    by (rewrite Htp, unsigned_lit by (unfold RATP; lia); unfold RATP, RERRNO; lia).
  rewrite Eerr in MU.
  unfold UNLINK_STACK in *.
  assert (WOK : Forall (rclient_write_ok (oblocks [] ++ cl_LB c))
                  [(bv_unsigned sp - 80, bv_unsigned sp); (RERRNO, RERRNO + 4)]).
  { apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| constructor].
    right; left. cbn [fst snd]. unfold RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
  assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                           \/ LOCALE_CELL <= a < LOCALE_CELL + 8) ->
                outside [(bv_unsigned sp - 80, bv_unsigned sp); (RERRNO, RERRNO + 4)] a).
  { intros a Ha. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP, RERRNO in *.
    repeat split; lia. }
  assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside ERRNO_IV a ->
                 outside [(bv_unsigned sp - 80, bv_unsigned sp); (RERRNO, RERRNO + 4)] a).
  { intros a Hk Ho. destruct (gkept_split c s m [] sp tp lo a Henv Hk) as [Ha|Ha];
      unfold ERRNO_IV in Ho; cbn [outside] in *; destruct Ho as [Ho _]; repeat split; lia. }
  destruct (bridge_munch c s s' m m' [] sp tp lo _ ERRNO_IV Henv MU WM MI' WOK OUT KEPT ST'
              ltac:(exists ev; exact Herr') Ep Hrk) as [Henv' Hfr].
  unfold gz_post. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil| exact Ha0].
Qed.

(** fread's model: every leaf keeps the read fds and gives bytes (reads answer [map bv_unsigned]). *)
Lemma tleaf_pick_z : forall (s : GSt) a s', tleaf (pick_z s) (Ok (a, s')) -> s' = s.
Proof.
  intros s a s' H. unfold pick_z in H. unfold mbind at 1 in H. apply tleaf_ebind in H.
  destruct H as ([bs s1] & H1 & H2). cbn in H1. destruct H1 as [bs1 H1]. injection H1 as _ <-.
  cbn in H2. injection H2 as _ <-. reflexivity.
Qed.

Lemma bytes_of_unsigned : forall bs : list byte, Forall (fun x => 0 <= x < 256) (map bv_unsigned bs).
Proof.
  intros bs. rewrite Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma Forall_firstnZ : forall (P : Z -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma Forall_skipnZ : forall (P : Z -> Prop) k l, Forall P l -> Forall P (skipn k l).
Proof. intros P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma readW_leaf : forall fd n s v s', tleaf (g_sys_readW fd n s) (Ok (v, s')) ->
  rd_keepW s s' /\ Forall (fun x => 0 <= x < 256) (snd v).
Proof.
  intros fd n s v s' H. unfold g_sys_readW in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([s0 s1] & H1 & H2). cbn in H1. injection H1 as <- <-.
  cbn [fst snd] in H2.
  destruct (_ && _ && _); [| cbn in H2; discriminate H2].
  destruct (read_resW s fd n) as [[[r bs] s2]|] eqn:E; [| cbn in H2; discriminate H2].
  unfold mbind at 1 in H2. apply tleaf_ebind in H2. destruct H2 as ([B s3] & H3 & H4). cbn [fst snd] in H4.
  apply tleaf_pick_z in H3. subst s3.
  unfold mbind at 1 in H4. apply tleaf_ebind in H4. destruct H4 as ([u s4] & H5 & H6). cbn [fst snd] in H6.
  apply tleaf_msysG in H5. destruct H5 as [-> _].
  unfold mbind at 1 in H6. apply tleaf_ebind in H6. destruct H6 as ([u2 s5] & H7 & H8). cbn in H7.
  injection H7 as _ <-. cbn in H8. injection H8 as <- <-.
  split; [exact (read_resW_keep _ _ _ _ _ _ E)| apply bytes_of_unsigned].
Qed.

Lemma readv2W_leaf : forall fd n0 n1 s v s', tleaf (g_sys_readv2W fd n0 n1 s) (Ok (v, s')) ->
  rd_keepW s s' /\ Forall (fun x => 0 <= x < 256) (snd v).
Proof.
  intros fd n0 n1 s v s' H. unfold g_sys_readv2W in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([s0 s1] & H1 & H2). cbn in H1. injection H1 as <- <-.
  cbn [fst snd] in H2.
  destruct (_ && _ && _ && _); [| cbn in H2; discriminate H2].
  destruct (read_resW s fd (n0 + n1)) as [[[r bs] s2]|] eqn:E; [| cbn in H2; discriminate H2].
  unfold mbind at 1 in H2. apply tleaf_ebind in H2. destruct H2 as ([B0 s3] & H3 & H4). cbn [fst snd] in H4.
  apply tleaf_pick_z in H3. subst s3.
  unfold mbind at 1 in H4. apply tleaf_ebind in H4. destruct H4 as ([B1 s3] & H3 & H5). cbn [fst snd] in H5.
  apply tleaf_pick_z in H3. subst s3.
  unfold mbind at 1 in H5. apply tleaf_ebind in H5. destruct H5 as ([u s4] & H6 & H7). cbn [fst snd] in H7.
  apply tleaf_msysG in H6. destruct H6 as [-> _].
  unfold mbind at 1 in H7. apply tleaf_ebind in H7. destruct H7 as ([u2 s5] & H8 & H9). cbn in H8.
  injection H8 as _ <-. cbn in H9. injection H9 as <- <-.
  split; [exact (read_resW_keep _ _ _ _ _ _ E)| apply bytes_of_unsigned].
Qed.

Lemma stdio_read_leaf : forall f len s r s', tleaf (mg_stdio_read f len s) (Ok (r, s')) ->
  Forall (fun x => 0 <= x < 256) (mf_buf f) ->
  rd_keepW s s' /\ Forall (fun x => 0 <= x < 256) (fst r) /\ Forall (fun x => 0 <= x < 256) (mf_buf (snd r)).
Proof.
  intros f len s r s' H Hb. unfold mg_stdio_read in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([[r0 bs0] s1] & H1 & H2). cbn [fst snd] in H2.
  assert (L : rd_keepW s s1 /\ Forall (fun x => 0 <= x < 256) bs0).
  { destruct (len =? 1); [exact (readW_leaf _ _ _ _ _ H1)| exact (readv2W_leaf _ _ _ _ _ _ H1)]. }
  destruct L as [Hk Hb0].
  destruct (r0 <? 0); [cbn in H2; discriminate H2|].
  destruct (r0 =? 0); [cbn in H2; injection H2 as <- <-; split; [exact Hk|]; split; [constructor| exact Hb]|].
  destruct (r0 <=? len - 1); [cbn in H2; injection H2 as <- <-; split; [exact Hk|]; split; [exact Hb0| exact Hb]|].
  cbn in H2. injection H2 as <- <-. split; [exact Hk|].
  split; [apply Forall_firstnZ; exact Hb0| cbn [snd mf_buf mf_with_buf]; apply Forall_skipnZ; exact Hb0].
Qed.

Lemma fread_loop_leaf : forall fuel f len s r s', tleaf (mg_fread_loop fuel f len s) (Ok (r, s')) ->
  Forall (fun x => 0 <= x < 256) (mf_buf f) ->
  rd_keepW s s' /\ Forall (fun x => 0 <= x < 256) (fst r) /\ Forall (fun x => 0 <= x < 256) (mf_buf (snd r)).
Proof.
  induction fuel as [|fuel IH]; intros f len s r s' H Hb; cbn [mg_fread_loop] in H.
  - cbn in H. discriminate H.
  - destruct (len <=? 0).
    { cbn in H. injection H as <- <-. split; [apply rd_keepW_refl|]. split; [constructor| exact Hb]. }
    destruct (mf_eof f).
    { cbn in H. injection H as <- <-. split; [apply rd_keepW_refl|]. split; [constructor| exact Hb]. }
    unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([[bs1 f1] s1] & H1 & H2). cbn [fst snd] in H2.
    destruct (stdio_read_leaf _ _ _ _ _ H1 Hb) as (Hk1 & Hb1 & Hf1). cbn [fst snd] in Hb1, Hf1.
    destruct (zlen bs1 =? 0).
    { cbn in H2. injection H2 as <- <-. split; [exact Hk1|]. split; [constructor| exact Hf1]. }
    unfold mbind at 1 in H2. apply tleaf_ebind in H2. destruct H2 as ([[rest f2] s2] & H3 & H4). cbn [fst snd] in H4.
    destruct (IH _ _ _ _ _ H3 Hf1) as (Hk2 & Hb2 & Hf2). cbn [fst snd] in Hb2, Hf2.
    cbn in H4. injection H4 as <- <-.
    split; [exact (rd_keepW_trans _ _ _ Hk1 Hk2)|]. split; [cbn [fst]; apply Forall_app; split; assumption| exact Hf2].
Qed.

Lemma fread_leaf : forall f n s r s', tleaf (mg_fread f n s) (Ok (r, s')) -> Forall (fun x => 0 <= x < 256) (mf_buf f) ->
  rd_keepW s s' /\ Forall (fun x => 0 <= x < 256) (fst r) /\ Forall (fun x => 0 <= x < 256) (mf_buf (snd r)).
Proof.
  intros f n s r s' H Hb. unfold mg_fread in H. cbv zeta in H.
  unfold mbind at 1 in H. apply tleaf_ebind in H. destruct H as ([[rest f1] s1] & H1 & H2). cbn [fst snd] in H2.
  destruct (fread_loop_leaf _ _ _ _ _ _ H1 ltac:(cbn [mf_buf mf_with_buf]; apply Forall_skipnZ; exact Hb))
    as (Hk & Hr & Hf). cbn [fst snd] in Hr, Hf.
  cbn in H2. injection H2 as <- <-.
  split; [exact Hk|]. split; [cbn [fst]; apply Forall_app; split; [apply Forall_firstnZ; exact Hb| exact Hr]| exact Hf].
Qed.

(** fread on a read FILE into the caller's buffer:        's [freadL_proof] (MgS/MgU.MgS.FreadL.v); the munch shape (its
    stack, the buffer, the FILE, errno); the model facts from [fread_leaf]. *)
Theorem mgc_fread_ok : mgc_fread rfC FREAD_STACK.
Proof.
  intros f D n st0 Hfd Hwr Hn. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & (lk & Hrf & Hlk) & Hbyt & (jd & Hjd) & HspD & HD47 & HDB & -> & -> & -> & ->). subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Henv as Henv0. apply genvW_genv in Henv0. destruct Henv0 as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi0 & Hgfd
                   & H47).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr f) FILE_BLOCK Henv ltac:(left; reflexivity)) as HFimg.
  change (gaddr (mf_ptr f)) with (mf_addr f) in *. unfold FILE_BLOCK in *.
  pose proof (freadL_proof ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz 1) (wz n) (wz (mf_addr f)) a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s f (mf_addr f) (mf_fd f) lk D n lo rr_guard errv jd
                eq_refl Hfd Hrf ltac:(rewrite NTP; exact Hlk) Hjd Hn HspD ltac:(right; lia) HD47 HF0 HFlo HFimg Hst Hlo
                ltac:(lia) Herrno NTP Hmi (genvW_ssp _ _ _ _ _ _ _ Henv) eq_refl eq_refl eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & jd' & Ems
                     & Ha0 & MU & WM & MI' & ST' & SSP' & Herr' & Ep & Hzl & Hbuf' & Eptr & Efd & Ewr & Hact & Hlk').
  destruct (fread_leaf f n s r s' Hleaf Hbyt) as (Hrk & Hbr & Hbf).
  assert (Eerr : bv_unsigned tp + -164 = RERRNO)
    by (rewrite NTP, unsigned_lit by (unfold RATP; lia); unfold RATP, RERRNO; lia).
  rewrite Eerr in MU.
  set (W := [(bv_unsigned sp - FREAD_STACK, bv_unsigned sp); (D, D + n); (mf_addr f, mf_addr f + 1264);
             (RERRNO, RERRNO + 4)]) in MU.
  assert (WOK : Forall (rclient_write_ok (oblocks (mf_blk f) ++ cl_LB c)) W).
  { unfold W. apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [left; cbn [fst]; lia|].
    apply Forall_cons.
    - right; right. exists (fst (mf_ptr f), mf_addr f, 1264). split.
      + apply in_or_app. left. rewrite oblocks_blk. left. reflexivity.
      + cbn [fst snd blk_addr blk_size]. lia.
    - apply Forall_cons; [| constructor]. right; left. cbn [fst snd].
      unfold RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
  assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                           \/ LOCALE_CELL <= a < LOCALE_CELL + 8) -> outside W a).
  { intros a Ha. unfold W. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP, RERRNO in *.
    repeat split; lia. }
  assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside [(D, D + n)] a -> outside W a).
  { intros a Hk Ho. cbn [outside] in Ho. destruct Ho as [Ho _]. unfold W. cbn [outside].
    destruct Hk as [Ha|[(b & Hb & H1 & H2)|Hs]].
    - unfold RERRNO in *. repeat split; lia.
    - destruct (genv_block c (gclean s) m (mf_blk f) sp tp lo b E ltac:(apply in_or_app; right; exact Hb))
        as (Hb0 & _ & Hb2 & Hb3).
      pose proof (genv_sep c (gclean s) m (mf_blk f) sp tp lo (fst (mf_ptr f), mf_addr f, 1264) b E
                    ltac:(rewrite oblocks_blk; left; reflexivity) Hb) as Hsep.
      cbn [blk_addr blk_size fst snd] in Hsep. unfold RERRNO in *. repeat split; lia.
    - unfold gstatic, RELRO_LO, RELRO_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in Hs.
      unfold RERRNO. repeat split; lia. }
  destruct (bridge_munch c s s' m m' (mf_blk f) sp tp lo W [(D, D + n)] Henv MU WM MI' WOK OUT KEPT ST'
              ltac:(exists ev; exact Herr') Ep Hrk) as [Henv' Hfr].
  assert (Ea : mf_addr (snd r) = mf_addr f) by (unfold mf_addr; rewrite Eptr; reflexivity).
  unfold gz_post. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
  split; [exact Ha0|]. split; [exact Hzl|]. split; [exists jd'; exact Hbuf'|].
  split; [exact Eptr|]. split; [exact Efd|]. split; [exact Ewr|].
  split; [exists lk; rewrite Ea, Efd; split; [right; exact Hact| rewrite <- NTP; exact Hlk']|].
  split; [exact Hrk|]. split; [exact Hbr| exact Hbf].
Qed.

(** perror(P) with a rodata message:        's [perror_proof] (MgS/MgU.MgS.Perror.v) at [towrite_proof]; the munch shape (the
    whole free stack and stderr's FILE); the model's state kept; strerror is [gm_strerrorW]. *)
Theorem mgc_perror_ok : mgc_perror errno_isC gm_strerrorW PERROR_DEPTH.
Proof.
  intros path P e st0 Hpl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & Herr & (ev & Hev & Eev) & Hstr & Hslk & ->) Hlo Hsp Hfc. subst st0 e.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof Henv as Henv0. apply genvW_genv in Henv0. destruct Henv0 as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & _ & Htp & Hmi0 & Hgfd & H47).
  pose proof Hgt as Hgt'. unfold GLOBALS_TOP in Hgt'.
  pose proof Hstr as [_ Hnz].
  destruct (ro_path_at m P path Hmi Hstr Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
  assert (Lb : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  assert (Hmsg : msg_ok m (bv_unsigned (wz P)) path lo (bv_unsigned sp)).
  { rewrite unsigned_lit by lia. right. unfold zlength. rewrite <- Lb.
    split; [exists sl; split; [exact HPb|]; split; [exact Hpad|]; split; [left; lia| left; lia]|].
    split; [exact Hnz|]. unfold zlen in Hpl. rewrite Lb. split; lia. }
  pose proof (perror_proof towrite_proof ra sp gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m s lo rr_guard ev path Htp Herr ltac:(rewrite Htp; exact Hev)
                ltac:(unfold loc_cell, LOCALE_CELL, GLOBAL_LOCALE in Hloc; exact Hloc) Hmsg Hst Hlo Hgt
                (genvW_ssp _ _ _ _ _ _ _ Henv) Hmi) as HW.
  eapply implM_mono; [exact HW|].
  intros r s' ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & Ems & MU & WM & MI'
                   & ST' & Herr' & SSP' & Est).
  subst s'.
  assert (WOK : Forall (rclient_write_ok (oblocks [] ++ cl_LB c))
                  [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]).
  { apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [| constructor].
    right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia. }
  assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                           \/ LOCALE_CELL <= a < LOCALE_CELL + 8) ->
                outside [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
  { intros a Ha. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP in *.
    repeat split; lia. }
  assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside MG_STDERR_IV a ->
                 outside [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] a).
  { intros a Hk Ho. destruct (gkept_split c s m [] sp tp lo a Henv Hk) as [Ha|Ha];
      unfold MG_STDERR_IV in Ho; cbn [outside] in *; destruct Ho as [Ho _]; repeat split; lia. }
  assert (Herr2 : exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]).
  { exists ev. rewrite Htp. apply (rw_cells_transport usegs _ m m' _ _ Hev MU WM).
    cbn [disjoint_from cells_size csize Nat.add]. rewrite unsigned_lit by (unfold RATP; lia).
    unfold RATP. split; [lia| split; [lia| exact I]]. }
  destruct (bridge_munch c s s m m' [] sp tp lo _ MG_STDERR_IV Henv MU WM MI' WOK OUT KEPT ST' Herr2 eq_refl
              (rd_keepW_refl s)) as [Henv' Hfr].
  unfold gz_post. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil| exact Herr'].
Qed.

(** strcmp's result is 0 exactly on equal strings of nonzero bytes. *)
Lemma strcmp_m_zero : forall s1 s2, Forall (fun c => 0 < c < 256) s1 -> Forall (fun c => 0 < c < 256) s2 ->
  (mg_strcmp_m s1 s2 = 0 <-> s1 = s2).
Proof.
  induction s1 as [|c1 r1 IH]; intros [|c2 r2] H1 H2; cbn [mg_strcmp_m].
  - split; intros; reflexivity.
  - inversion H2 as [|? ? Hc2 _]; subst. split; [intros E; exfalso; lia| intros E; discriminate E].
  - inversion H1 as [|? ? Hc1 _]; subst. split; [intros E; exfalso; lia| intros E; discriminate E].
  - inversion H1 as [|? ? Hc1 H1']; inversion H2 as [|? ? Hc2 H2']; subst.
    destruct (Z.eqb_spec c1 c2) as [->|Hne].
    + rewrite (IH r2 H1' H2'). split; [intros ->; reflexivity| intros E; injection E as E; exact E].
    + split; [intros E; exfalso; lia| intros E; injection E as E1 _; exfalso; lia].
Qed.

(** strcmp on two rodata strings:        's [mg_strcmp_spec] (MgS/MgU.MgS.Strcmp.v); memory untouched, no stack. *)
Theorem mgc_strcmp_ok : mgc_strcmp 0.
Proof.
  intros P1 P2 bs1 bs2 st0. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & (Hro1 & Hnz1) & -> & (Hro2 & Hnz2) & -> & HP1 & HP1' & HP2 & HP2') Hlo Hsp Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  assert (B1 : bytes_at usegs m P1 (sc_zb (bs1 ++ [0]))).
  { apply (ro_bytes_at usegs m P1 _ Hmi); [lia| unfold sc_zb; rewrite length_map, length_app; cbn [length];
                                            unfold zlen in *; lia| exact Hro1]. }
  assert (B2 : bytes_at usegs m P2 (sc_zb (bs2 ++ [0]))).
  { apply (ro_bytes_at usegs m P2 _ Hmi); [lia| unfold sc_zb; rewrite length_map, length_app; cbn [length];
                                            unfold zlen in *; lia| exact Hro2]. }
  apply implM_ret.
  eapply evt_mono; [exact (mg_strcmp_spec ra sp gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 F fc m P1 P2 bs1 bs2 B1 B2
                             Hnz1 Hnz2 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)|].
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  exists u0, u1, u2, (wz (mg_strcmp_m bs1 bs2)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m.
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|].
  split; [apply keeps_nil|]. exists (mg_strcmp_m bs1 bs2). split; [reflexivity| apply strcmp_m_zero; assumption].
Qed.

(** fclose on a read FILE:        's [fcloseRL_proof] (MgS/MgU.MgS.FcloseRL.v); the heap-shape bridge. *)
Theorem mgc_fclose_r_ok : mgc_fclose_r rfC FCLOSE_STACK.
Proof.
  intros f st0 Hwr Hfd. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & (lk & Hrf & Hlk) & Hrb & Hofl & ->). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. rewrite oblocks_blk in HR. cbn [app] in HR.
  unfold GLOBALS_TOP in Hgt.
  unfold mf_addr in Hrf, Hlk, Hrb, Hofl |- *.
  destruct (mf_ptr f) as [bp Fp] eqn:Ep. cbn [fst snd gaddr] in *. unfold FILE_BLOCK in HR.
  pose proof (fcloseRL_proof ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m s f bp Fp (mf_fd f) lk (cl_LB c) lo (cl_B c) errv Ep eq_refl Hwr Hrf
                ltac:(rewrite Htp; exact Hlk) Hfd HR Hrb Hofl Hax HspB Hst Hac ltac:(lia) Hlo Herrno Htp Hmi eq_refl)
    as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & ev & Ems & MI' & ST'
                     & Herr' & Hax' & HR' & Hofl' & Hpres & Hfa & Hso & Hr).
  pose proof (kR_fclose f s r s' Hleaf) as Hrk.
  destruct (bridge_heap c s s' m m' (mf_blk f) [] sp tp lo [(OFL_HEAD, OFL_HEAD + 8)] Henv HR' Hpres
              ltac:(intros a Ha; cbn [outside]; unfold OFL_HEAD, RELRO_LO, RELRO_HI in *; split; [lia| exact I])
              ltac:(intros a Ha; cbn [outside]; unfold OFL_HEAD, LOCALE_CELL, RATP in *; split; [lia| exact I])
              Hax' ST' ltac:(exists ev; exact Herr') MI' Hfa Hso Hrk) as [Henv' Hfr].
  unfold gz_post. exists u0, u1, u2, (wz r), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
  split; [exact Ems|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|]. split; [reflexivity|]. split; [exact Hr|]. split; [exact Hofl'| exact Hrk].
Qed.

End Br2.
