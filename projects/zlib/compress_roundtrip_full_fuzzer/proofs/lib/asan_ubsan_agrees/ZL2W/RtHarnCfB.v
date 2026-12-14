(*               (          ): ZL2W/RtHarnCfB.v from ZL2W/RtHarnCf.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtHarnCfB — the harness's caller-frame facts (g-residue,           ; census F1,             ).  NEW.
    The fuzz target (       ) saves its ENTRY ra and s0 in its frame record (sd ra,184(sp) / sd s0,176(sp)) and runs
    with s0 = its entry sp (add s0,sp,192).  So the ASan unwinder, at every malloc / free call inside it, reads the
    frame record at s0 - 16 and then the entry s0.  The tables (RT_iface SITE_TRACES) hold those sites as
    [ra;        ] rows, which is exactly true when the target is entered from the driver's call (jal at        ) with
    an entry s0 that is a stop for the unwinder.
    - [harn_ent_ok rax s0x sp0]: the entry facts FUZZ now carries (F1): rax =        , the entry s0 a stop at the
      entry sp, and the entry sp under the stack top;
    - [harn_sv_ok sv sp0]: the same, for a saved-register list in RtM3DefsB's m3a_saves form;
    - [top_saves_cells]: the frame record's two cells, read out of the harness top end (m3a_top_end);
    - [harn_cf_uw] / [harn_cf_u2]: the restated malloc / free / run_end and uncompress2 caller-frame facts at a call
      inside the target, from the frame record.
    B carry (           round fzb8,        11-10;               ): the RT-both target (rtb_entry_entry) carves a
    256-byte save area (addi sp,-256) and saves its callee-saved registers at 152 .. 248 (UB_rt_entry_plan
    lfb_saved, at the entry sp - 104), so its frame record is ra at 248(sp) and s0 at 240(sp): the entry sp - 8 and
    - 16, as at A; the target runs with s0 = its entry sp (lfb_s1).  The driver call returns to         (W5B/A
    RT_iface SITE_TRACES [r;        ]); the oneshot uncompress2 call returns to         (UB_rt_entry_mem
    lmb_ret_u2).  Hand edits over the carry: [harn_sv_ok] and [sv_saves_cells] (A: top_saves_cells) read the
    save area as lfb_saved at the entry sp - 104, the form RtM3DefsB / RtM3DefsPB state it in (A: m3a_saves in
    m3a_top_end), and [harn_cf_u2] is at        . *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2KitB2 UB_rt_entry_plan.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DefsJKB RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtSymsB.
(* r2: open's no-slash premise names the trusted Namei function *)
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Namei.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** the harness's entry facts (F1): entered from the driver's call, its entry s0 a stop for the unwinder *)
Definition harn_ent_ok (rax s0x sp0 : word) : Prop :=
  bv_unsigned rax = 0x85350
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.fp_stop (bv_unsigned sp0) (bv_unsigned s0x)
  /\ bv_unsigned sp0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.USTACK_TOP.

(** the same, for the saved registers the plan chain records *)
Definition harn_sv_ok (sv : list cell) (sp0 : word) : Prop :=
  exists rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word,
    sv = lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x /\ harn_ent_ok rax s0x sp0.

(** the frame record (entry s0, entry ra) at sp0 - 16, out of the save area at sp0 - 104 (B: lfb_saved; the name is
           's       , B's replacement for A's top_saves_cells) *)
Lemma sv_saves_cells : forall (m : mem) (sp0 : word) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word),
  rw_cells psegs m (bv_unsigned sp0 - 104) (lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax].
Proof.
  intros m sp0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x H.
  unfold lfb_saved in H.
  change [C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax]
    with ([C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x]
          ++ [C8 s0x; C8 rax]) in H.
  apply rwc_app in H. destruct H as [_ H].
  eapply rwc_eq; [exact H|]. cbn [cells_size csize]. lia.
Qed.

(** the unwinder's chain from a call inside the target: the frame record, then the entry s0 (a stop) *)
Lemma harn_chain : forall (m : mem) (sp sp0 rax s0x : word),
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.uw_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.USTACK_TOP
    m (bv_unsigned sp) (bv_unsigned sp0) [0x85350].
Proof.
  intros m sp sp0 rax s0x (HR & HS & HT) H1 H2 HC.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.uw_chain].
  split; [lia|]. split; [exact H2|]. split; [exact HT|].
  pose proof (bv_unsigned_in_range 64 s0x) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  exists (bv_unsigned s0x). split; [lia|]. split; [| exact HS].
  rewrite Z_to_bv_bv_unsigned. rewrite <- HR, Z_to_bv_bv_unsigned.
  eapply rwc_eq; [exact HC| lia].
Qed.

(** malloc / free / run_end at a two-element site [r;        ] inside the target *)
Lemma harn_cf_uw : forall (m : mem) (r : Z) (sp sp0 rax s0x : word),
  In [r; 0x85350] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.SITE_TRACES -> 0 <= r < 2 ^ 64 ->
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  RtM2DefsJKB.cf_uw (wz r) sp sp0 m.
Proof.
  intros m r sp sp0 rax s0x HI HR HE H1 H2 HC.
  unfold RtM2DefsJKB.cf_uw, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.unwind_ch.
  exists [0x85350]. rewrite unsigned_lit by lia. split; [exact HI|]. exact (harn_chain m sp sp0 rax s0x HE H1 H2 HC).
Qed.

(**           (v6; the B twin of            ): the site LLVMFuzzerTestOneInput + off (UB_rt_entry_mem.lmb_ret_u2),
    symbol + offset.  uncompress2's: its caller is the target's oneshot call *)
Lemma harn_cf_u2 : forall (m : mem) (sp sp0 rax s0x : word),
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  RtM2DefsJKB.cf_u2 (wz (symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x7c0))) sp sp0 m.
Proof.
  intros m sp sp0 rax s0x HE H1 H2 HC. unfold RtM2DefsJKB.cf_u2.
  rewrite unsigned_lit by lia. split; [reflexivity|]. exact (harn_chain m sp sp0 rax s0x HE H1 H2 HC).
Qed.

(** the SITE_TRACES rows of the target's eleven malloc / free sites, by computation *)
Ltac harn_row := unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.SITE_TRACES,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ALLOC_RAS; cbn [map app In];
  repeat (first [left; reflexivity| right]).

(** r2 (KFIX,           s1): open's no-slash premise from the harness's own test.  stream_file returns before any
    open when memchr(name, '/', len) finds one (source l.562; ASan        , B         lfb_ret_mc1), so on the open path the name holds no
    47 byte, which is exactly the trusted path_has_slash = false at the name's bytes. *)
Lemma no_slash_of_memchr : forall name : list Z, Forall (fun x => 0 <= x < 256) name ->
  existsb (Z.eqb 47) name = false ->
  Namei.path_has_slash (RtM2Defs.zbytes name) = false.
Proof.
  intros name HF HE. unfold Namei.path_has_slash, RtM2Defs.zbytes.
  induction name as [|x name IH]; [reflexivity|].
  cbn [map existsb] in *. apply Forall_cons_iff in HF as [Hx HF]. apply orb_false_iff in HE as [H1 H2].
  apply orb_false_iff. split; [| exact (IH HF H2)].
  destruct (bv_eqb (Z_to_bv 8 x) Namei.slash_byte) eqn:EB; [| reflexivity].
  exfalso. apply Fs.bv_eqb_eq in EB. unfold Namei.slash_byte in EB.
  apply (f_equal bv_unsigned) in EB. rewrite !Z_to_bv_unsigned in EB.
  rewrite (bv_wrap_small 8 x) in EB by (unfold bv_modulus; cbn; lia).
  rewrite (bv_wrap_small 8 47) in EB by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq in H1. lia.
Qed.
