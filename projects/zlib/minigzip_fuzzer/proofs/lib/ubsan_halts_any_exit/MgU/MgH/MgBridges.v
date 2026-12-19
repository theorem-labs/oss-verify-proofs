(** * MgH.MgBridges — minigzip S2 (       ): MgCallees' stdio shapes from        's raw statements.
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    [mgc_fwrite_ok]: MgS/Fwrite's [fwrite_proof] at the gz layer's env.  The env gives the raw premises (free
    stack, mem_inv, the stack guard through RHEAP's globals, the FILE block in the heap below the stack, the
    buffer the client's and apart from the FILE); fwrite's post (memory changed only below sp and in the FILE,
    the process state kept) gives the env back through [law_own_write], and the model's leaves
    (MgKeep) give fwrite's count and that every held file is still held. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Br.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The caller's frame across a call that changes only the process part it keeps and files a read keeps. *)
Lemma gframeW_state : forall c s s' m m' sp X,
  gframeW c s s m m' sp X -> gs_p s' = gs_p s -> rd_keepW s s' -> gframeW c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X H Ep Hk. apply gframeW_gframe in H. apply gframeW_gframe.
  destruct H as [(Hm & H2 & H3 & H4) _]. split; [| exact Hk].
  split; [exact Hm|]. rewrite !gclean_p, Ep in *. split; [exact H2|]. split; [exact H3|].
  apply ghost_keep_gclean.
Qed.

(** The stack guard the stdio code checks, from RHEAP's globals. *)
Lemma genvW_ssp : forall c s m O sp tp lo, genvW c s m O sp tp lo -> ssp_cells m rr_guard.
Proof.
  intros c s m O sp tp lo H. apply genvW_genv in H. destruct H as [(HR & _) _].
  destruct (RHEAP_globals_mg _ _ _ HR) as (_ & G1 & G2).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in *. split; assumption.
Qed.

(** A client range of the env lies below lo or above sp. *)
Lemma gclientW_out : forall c s m O sp tp lo A n, genvW c s m O sp tp lo -> gclientW c s sp A n -> 0 <= n ->
  A + n <= lo \/ bv_unsigned sp <= A.
Proof.
  intros c s m O sp tp lo A n E [Hc _] Hn. apply genvW_genv in E. destruct E as [E _].
  destruct Hc as [[H1 _]|[(b & Hb & H1 & H2)|H]]; [right; exact H1| left| left].
  - destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H3 & _).
    lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Lemma gclientW_hi : forall c s m O sp tp lo A n, genvW c s m O sp tp lo -> gclientW c s sp A n ->
  A + n <= lo \/ A + n <= cl_B c.
Proof.
  intros c s m O sp tp lo A n E [Hc _]. apply genvW_genv in E. destruct E as [E _].
  destruct Hc as [[_ H1]|[(b & Hb & H1 & H2)|H]]; [right; exact H1| left| left].
  - destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H3 & _).
    lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Theorem mgc_fwrite_ok : mgc_fwrite.
Proof.
  intros f Bf bs st0 Hwr Hfd Hlen. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hwf & Hbytes & Hcl & HB0 & -> & -> & -> & ->). subst st0.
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
  pose proof (fwrite_proof ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz 1) (wz (zlen bs)) (wz (mf_addr f)) a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s f (mf_addr f) (mf_fd f) bs Bf lo rr_guard
                eq_refl Hwf Hfd Hst Hlo ltac:(lia) HF0 HFlo HFimg (genvW_ssp _ _ _ _ _ _ _ Henv) Hmi Hbytes
                ltac:(lia) ltac:(unfold zlen; lia)
                ltac:(right; split; lia) Hlen eq_refl eq_refl eq_refl eq_refl) as HW.
  eapply implM_mono; [apply implM_reach; exact HW|].
  intros r s' ms' [Hpost Hleaf].
  destruct Hpost as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & Ems & MU & WM & MI'
                     & ST' & SSP' & Ep & Er & Hwf').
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


(** A byte the caller keeps lies in RHEAP's client range (stack above sp, client block, static but mallocng's). *)
Lemma gkept_rclient : forall c sp a, gkept c sp a -> rclient_addr (cl_LB c) sp a.
Proof.
  intros c sp a [H|[H|H]]; [left; exact H| right; right; exact H|].
  right; left. unfold gstatic in H. unfold RELRO_LO, RELRO_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in H.
  split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. intros [Hs|[Hs|[Hs|Hs]]]; lia.
Qed.

Theorem mgc_fclose_w_ok : mgc_fclose_w.
Proof.
  intros f st0 Hwr Hfd. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Es & Hwf & Hrb & Hofl & ->). subst st0.
  pose proof Henv as Henv0. apply genvW_genv in Henv0.
  destruct Henv0 as [(HR & Hrel & Hax & HspB & HB62 & Hst & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi & Hgfd
                      & H47) Hloc].
  rewrite gclean_p in HR. unfold mf_blk, oblocks in HR. cbn [map app] in HR.
  unfold mf_addr in Hwf, Hrb, Hofl |- *.
  destruct (mf_ptr f) as [bp Fp] eqn:Ep. unfold oblock in HR. cbn [fst snd gaddr] in *.
  unfold GLOBALS_TOP in Hgt.
  pose proof (fclose_proof ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m s f bp Fp (mf_fd f) (cl_LB c) lo (cl_B c) errv Ep eq_refl Hwr Hwf Hfd HR Hrb Hofl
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

End Br.
