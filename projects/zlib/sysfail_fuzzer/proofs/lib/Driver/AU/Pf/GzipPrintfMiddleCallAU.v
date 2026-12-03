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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require PrintfSuffixPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfBufferCallAU GzipPrintfDecisionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats.

 
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz (AddrAUS.f_gzvprintf + 0x3ec)).

Local Lemma native_shadow a : ShadowA.shadow_of a = shad a.
Proof. unfold ShadowA.shadow_of, ShadowA.SHB, shad, ASHOFF. lia. Qed.

Lemma shadow_byte m R RNG a :
  rclean m R -> inreg R a 1 -> rrng RNG R ->
  exists sh, 0 <= sh <= 7 /\ (sh = 0 \/ a mod 8 < sh) /\
    ov_read_bytes asegs m (wa (ShadowA.shadow_of a)) 1 = Some [Z_to_bv 8 sh] /\
    rng RNG (ShadowA.shadow_of a) 1.
Proof.
  intros ((unpoisoned & hull & _ & _) & _) [low high] space.
  destruct (Shadow.unpoisoned_check asegs m _ _ a 1 unpoisoned low high ltac:(lia)
    ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia)) as (b & cells & ok).
  assert (range : 0 <= Shadow.sval b <= 7) by (destruct ok as [zero | [bound offset]]; lia).
  exists (Shadow.sval b). split; [exact range|]. split; [destruct ok as [z|[bound off]]; [left|right]; lia|].
  assert (value : Z_to_bv 8 (Shadow.sval b) = b).
  { apply bv_eq_signed. change (Shadow.sval (Z_to_bv 8 (Shadow.sval b)) = Shadow.sval b). apply Shadow.sval_lit; lia. }
  rewrite value. rewrite native_shadow.
  split.
  - destruct cells as [[_ bytes] _]. change (bytes_at asegs m (shad a) [b]) in bytes.
    replace (shad a) with (shad a + Z.of_nat 0) by lia.
    exact (bytes_at_ov_read asegs m _ [b] 0 1 bytes ltac:(cbn; lia)).
  - destruct hull as (lo & hi & al & ah & lo0 & hi0).
    pose proof (Shadow.rng_shad_sub RNG _ _ a (a+1) space ltac:(lia) ltac:(lia) ltac:(lia) lo0
      ltac:(Z.div_mod_to_equations; lia)) as span.
    replace (a+1-1) with a in span by lia. replace (shad a+1-shad a) with 1 in span by lia.
    exact span.
Qed.
Section NativeCall.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32) (m : mem) (p D n A VA r : Z)
    (initial : list byte) (fmt : list Z) (slots : list word) (args : list parg) (out : list Z) (lo : Z) (canary : word).
  Local Notation original := (initial ++ [Z_to_bv 8 0]).
  Local Notation size_reg := (wz (p+40)).
  Local Notation size_shadow := (wz (ShadowA.shadow_of (p+40))).
  Local Definition returned := PrintfSuffixPost.vsnA_post ret sp gp tp s0 s1 s2 s3 s4 size_reg (wz D) s7 s8
    (wz ShadowA.SHB) size_shadow s11 F D n r out lo canary m original.
  Local Definition finish (off : Z) bt0 bt1 bt2 ba0 ba1 ba2 ba3 ba4 ba5 ba6 ba7 bs6 bt3 bt4 bt5 bt6
    (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem) :=
    evtF asegs RNG Q
      (MS (mkR ret sp gp tp bt0 bt1 bt2 s0 s1 ba0 ba1 ba2 ba3 ba4 ba5 ba6 ba7 s2 s3 s4 size_reg bs6 s7 s8
             (wz ShadowA.SHB) size_shadow s11 bt3 bt4 bt5 bt6) Ft (wz (AddrAUS.f_gzvprintf+off)) fc' None m' (seg_rom asegs)).

  Theorem call_and_decide rstk rpfx RDst :
      rw_cells asegs m D [CB (Z.to_nat n) original] -> 1 <= n < 2^31 ->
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

    length initial = Z.to_nat (n-1) -> 0 <= r < 2^31 ->
    0 <= p -> p+248 <= lo -> (p+248 <= D \/ D+n <= p) ->
    rng RNG p 248 -> rng RNG (ShadowA.shadow_of (p+40)) 1 ->
    bytes_at asegs m (ShadowA.shadow_of (p+40)) [Z_to_bv 8 0] ->
    rw_cells asegs m (p+40) [C4 (wz n)] ->
    (forall bt0 bt1 bt2 ba1 ba2 ba3 ba4 ba5 ba6 ba7 bt3 bt4 bt5 bt6 Ft fc' m',
      returned (MS (mkR ret sp gp tp bt0 bt1 bt2 s0 s1 (wz r) ba1 ba2 ba3 ba4 ba5 ba6 ba7 s2 s3 s4 size_reg
               (wz D) s7 s8 (wz ShadowA.SHB) size_shadow s11 bt3 bt4 bt5 bt6)
               Ft ret fc' None m' (seg_rom asegs)) ->
      ((r=0 \/ n<=r) -> forall w1, finish 0x434 bt0 bt1 bt2 (wz 0) w1 ba2 ba3 ba4 ba5 ba6 ba7 (wz D) bt3 bt4 bt5 bt6 Ft fc' m') /\
      (0<r<n -> forall w1 w2, finish 0x470 bt0 bt1 bt2 (wz r) w1 w2 ba3 ba4 ba5 ba6 ba7 (wz (D+n-1)) bt3 bt4 bt5 bt6 Ft fc' m')) ->
    evtF asegs RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz A) (wz VA) a4 a5 a6 a7 s2 s3 s4 size_reg
             (wz D) s7 s8 (wz ShadowA.SHB) size_shadow s11 t3 t4 t5 t6)
          F (wz (AddrAUS.f_gzvprintf+0x3e8)) fc None m (seg_rom asegs)).
  Proof.
    intros buf size PSTR STS result va vargs safe_args stk depth high sp47 ssp MI frm global D47 noalias
      va_lo va_hi va_sep env stack_clean stack_lo stack_hi pfx_clean pfx_range dest_clean dest_range
      stack_rng image_rng va_rng dest_rng rstk_rng rpfx_rng rdest_rng ilen range P0 Pstk Pdst
      state_rng stshadow_rng stshadow size_cell resume.
    zstep. zstep. eapply evtF_cut.
    { eapply GzipPrintfBufferCallAU.call with (r:=r) (out:=out) (fmt:=fmt) (args:=args) (junk:=original)
        (rstk:=rstk) (rpfx:=rpfx) (RDst:=RDst) (initial:=initial); first [eassumption | reflexivity]. }
    intros ms [post last]. change (returned ms) in post. pose proof post as state.
    unfold returned, PrintfSuffixPost.vsnA_post in state.
    destruct state as (bt0 & bt1 & bt2 & ba1 & ba2 & ba3 & ba4 & ba5 & ba6 & ba7 & bt3 & bt4 & bt5 & bt6 & Ft & fc' & m' &
      -> & mu & wm & mi & _ & _ & _ & _ & _). cbn [ms_mem MS] in last.
    rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x3ec) ltac:(split; lia) eq_refl) in *.
    destruct (resume _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post) as [empty fits].
    assert (app : appW [(lo,bv_unsigned sp);(D,D+n)]).
    { pose proof (shclean_app_blk _ _ _ _ _ (rclean_shclean _ _ dest_clean)) as [ordered [[base al]|[ah top]]].
      all: unfold inreg in dest_range; apply appW_cons; [right; lia|apply appW_cons; [first [left; lia | right; lia]|apply appW_nil]]. }
    assert (clean : rclean m' RDst) by (eapply rclean_transport; eassumption).
    destruct (shadow_byte m' RDst RNG (D+n-1) clean ltac:(unfold inreg in *; lia) rdest_rng) as (shadow & sr & ordinary & read & covering).
    assert (field : rw_cells asegs m' (p+40) [C4 (wz n)]).
    { eapply rw_cells_transport; [exact size_cell|exact mu|exact wm|]. cbn [disjoint_from cells_size csize]; lia. }
    assert (stable : bytes_at asegs m' (ShadowA.shadow_of (p+40)) [Z_to_bv 8 0]).
    { rewrite native_shadow in stshadow |- *.
      eapply bytes_at_transport; [exact stshadow|exact mu|].
      pose proof (shclean_app_blk _ _ _ _ _ (rclean_shclean _ _ dest_clean)) as [ordered [[base al]|[ah top]]].
      all: cbn [disjoint_from length]; unfold inreg in dest_range; rewrite Shadow.shad_div;
        unfold ICVSN_DEPTH in depth; unfold ASHOFF, Shadow.KLOW, Shadow.KHIGH in *; Z.div_mod_to_equations; lia. }
    assert (read_state : ov_read_bytes asegs m' (wa (ShadowA.shadow_of (p+40))) 1 = Some [Z_to_bv 8 0]).
    { replace (ShadowA.shadow_of (p+40)) with (ShadowA.shadow_of (p+40)+Z.of_nat 0) by lia.
      exact (bytes_at_ov_read asegs m' _ [Z_to_bv 8 0] 0 1 stable ltac:(cbn; lia)). }
    eapply GzipPrintfDecisionAU.decide with (D:=D) (n:=n) (p:=p) (shadow:=shadow).
    all: first [eassumption | unfold ICVSN_DEPTH in depth; unfold GLOBALS_TOP in *; lia].
  Qed.
End NativeCall.
