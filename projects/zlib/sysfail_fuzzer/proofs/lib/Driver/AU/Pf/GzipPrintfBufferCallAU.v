(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg F_snfileA F_vfprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_commonG F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require Import PrintfSuffixPost GzipPrintfSuffix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats.


Local Lemma skipn_at_index {X} (l : list X) i d : (i < length l)%nat ->
  skipn i l = nth i l d :: skipn (S i) l.
Proof. revert l. induction i; intros [|x l] len; try reflexivity; cbn in *; try lia; apply IHi; lia. Qed.
Lemma pr_rebytes : forall (m : mem) A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma pr_rw_range : forall (m : mem) a cs i n, rw_cells asegs m a cs -> (i + n <= cells_size cs)%nat ->
  rw_cells asegs m (a + Z.of_nat i) [CB n (firstn n (skipn i (cells_bytes cs)))].
Proof.
  intros m a cs i n C H. pose proof C as [[Hw _] _].
  pose proof (cells_bytes_length cs Hw) as LB.
  set (bs := cells_bytes cs) in *.
  assert (C' : rw_cells asegs m a
                 ([CB i (firstn i bs)] ++ [CB n (firstn n (skipn i bs))] ++ [CB (cells_size cs - i - n) (skipn (i + n) bs)])).
  { apply (pr_rebytes m a cs); [exact C | |].
    - cbn [app cells_wf cell_wf]. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. fold bs.
      replace (skipn (i + n) bs) with (skipn n (skipn i bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn. apply firstn_skipn. }
  apply rw_cells_app in C' as [_ C2]. apply rw_cells_app in C2 as [C3 _].
  cbn [cells_size csize] in C3. rewrite Nat.add_0_r in C3. exact C3.
Qed.

Lemma pr_rw_byte : forall (m : mem) a cs i, rw_cells asegs m a cs -> (i < cells_size cs)%nat ->
  rw_cells asegs m (a + Z.of_nat i) [CB 1 [nth i (cells_bytes cs) (Z_to_bv 8 0)]].
Proof.
  intros m a cs i C H. pose proof C as [[Hw _] _].
  pose proof (cells_bytes_length cs Hw) as LB.
  pose proof (pr_rw_range m a cs i 1 C ltac:(lia)) as R.
  replace (firstn 1 (skipn i (cells_bytes cs))) with [nth i (cells_bytes cs) (Z_to_bv 8 0)] in R; [exact R|].
  rewrite (skipn_at_index (cells_bytes cs) i (Z_to_bv 8 0))
    by lia.
  reflexivity.
Qed.

Lemma pr_nth_last : forall (X J0 : list byte) (z d : byte) kk nn, length X = kk -> length J0 = nn -> (kk <= nn)%nat ->
  nth nn (X ++ [z] ++ skipn kk (skipn 1 (J0 ++ [z]))) d = z.
Proof.
  intros X J0 z d kk nn LX LJ Hk.
  destruct (Nat.eq_dec kk nn) as [E | NE].
  - rewrite app_nth2 by lia. replace (nn - length X)%nat with 0%nat by lia. reflexivity.
  - rewrite app_nth2 by lia. replace (nn - length X)%nat with (S (nn - kk - 1)) by lia. cbn [app nth].
    rewrite nth_skipn, nth_skipn. rewrite app_nth2 by lia. rewrite LJ.
    replace (1 + (kk + (nn - kk - 1)) - nn)%nat with 0%nat by lia.
    reflexivity.
Qed.

Lemma pr_vsn_nul : forall (m : mem) D n k (o : list Z) (J0 : list byte),
  rw_cells asegs m D [CB (Z.to_nat k) (F_fmt_fp_lib.zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0];
                        CB (Z.to_nat (n - 1 - k)) (skipn (Z.to_nat k) (skipn 1 (J0 ++ [Z_to_bv 8 0])))] ->
  0 <= k <= n - 1 -> (Z.to_nat k <= length o)%nat -> length J0 = Z.to_nat (n - 1) ->
  rw_cells asegs m (D + n - 1) [C1 (Z_to_bv 8 0)].
Proof.
  intros m D n k o J0 C Hk Ho HJ.
  pose proof (pr_rw_byte m D _ (Z.to_nat (n - 1)) C ltac:(cbn [cells_size csize]; lia)) as R.
  rewrite Z2Nat.id in R by lia.
  cbn [cells_bytes cbytes] in R. rewrite app_nil_r in R.
  rewrite (pr_nth_last _ J0 _ _ (Z.to_nat k) (Z.to_nat (n - 1))) in R.
  - replace (D + (n - 1)) with (D + n - 1) in R by lia.
    apply (pr_rebytes m _ _ _ R); [split; exact I | reflexivity].
  - unfold F_fmt_fp_lib.zb. rewrite length_map, length_firstn. lia.
  - exact HJ.
  - lia.
Qed.

Section Call.
  Context {rc : runConstT}.
  Theorem call :
    forall RNG (rstk rpfx RDst : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (out : list Z) (r : Z)
           (lo : Z) (canary : word),
      a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
      rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
      pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
      GzipPrintfFormats.format_result fmt args out r ->
      va_area m VA slots -> pc_argsH RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ICVSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
      (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
      ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
      rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
      rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
      forall initial, length initial = Z.to_nat (n-1) -> junk = initial ++ [Z_to_bv 8 0] ->
      evtF asegs RNG (fun ms => PrintfSuffixPost.vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r out lo canary m junk ms /\ rw_cells asegs (ms_mem ms) (D+n-1) [C1 (Z_to_bv 8 0)])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f____interceptor_vsnprintf) fc None m (seg_rom asegs)).
Proof.
  intros. eapply evtF_mono.
  { eapply GzipPrintfSuffix.preserve with (r:=r) (fmt:=fmt) (args:=args) (junk:=junk)
      (rstk:=rstk) (rpfx:=rpfx) (RDst:=RDst); eassumption. }
  intros ms post. split; [exact post|].
  unfold PrintfSuffixPost.vsnA_post in post.
  repeat match type of post with ex _ => destruct post as [? post] end.
  cbv zeta in post. destruct post as (-> & _ & _ & _ & _ & _ & _ & _ & dst).
  cbn [ms_mem]. subst junk. unfold Prelim.zlength in dst.
  eapply pr_vsn_nul; [exact dst | unfold Prelim.zlength; lia | unfold Prelim.zlength; lia | assumption].
Qed.
End Call.
