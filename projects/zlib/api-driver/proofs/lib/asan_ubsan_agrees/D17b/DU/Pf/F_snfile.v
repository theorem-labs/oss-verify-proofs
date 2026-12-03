(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]






















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_syscalls F_memcpy StdioFiles Stdio_kit Stdio_kit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(** entry points of this image (P) *)
Definition SN_WRITE : Z := AddrU.f_sn_write.     (* sn_write *)
Definition VSNPRINTF : Z := AddrU.f_vsnprintf.
Definition SNPRINTF : Z := AddrU.f_snprintf.
Definition VFPRINTF : Z := AddrU.f_vfprintf.
Definition FWRITEX : Z := AddrU.f___fwritex.
Definition TOWRITE : Z := AddrU.f___towrite.

(** vfprintf's frame below the FILE: the lent buffer and the rest *)
Definition VF_FRAME : Z := 368.         (* = DP/Pf/F_vfprintf.VF_FRAME *)
Definition SNB_OFF : Z := 352.          (* internal_buf = Fp - 352 (vfprintf's sp + 16) *)
Definition SNSPAN : Z := 600.           (* the buffer span [Fp-352, Fp+248): lent buffer .. cookie *)

(* ================================================================= *)
(** ** The 232-byte FILE of vsnprintf (musl struct _IO_FILE, offsets as DP/StdioFiles) *)
(* ================================================================= *)
Definition snfile_cells (flags : word) (wend wpos wbase buf bufsize : Z) (mode : word) (CK : Z) : list cell :=
  [C4 flags; C4 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 SN_WRITE); C8 z64; C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 0xffffffff); C4 z64;
   C8 (Z_to_bv 64 CK); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64].

Lemma snfile_cells_size : forall flags wend wpos wbase buf bufsize mode CK,
  Z.of_nat (cells_size (snfile_cells flags wend wpos wbase buf bufsize mode CK)) = 232.
Proof. intros. reflexivity. Qed.

Lemma snfile_cells_flags_byte : forall m A flags wend wpos wbase buf bufsize mode CK,
  rw_cells psegs m A (snfile_cells flags wend wpos wbase buf bufsize mode CK) ->
  rw_cells psegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until CK. intros FC. unfold snfile_cells in FC.
  apply (proj1 (rw_cells_app psegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast3 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app psegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

(* ================================================================= *)
(** ** __towrite         on this FILE (leaf, 21 instructions; = DP/Pf/F_vfprintf.towrite_proof over [snfile_cells]) *)
(* ================================================================= *)
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Lemma towrite_sn : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (flags mode : word) (wend wpos wbase buf bufsize CK : Z),
  rw_cells psegs m (bv_unsigned a0) (snfile_cells flags wend wpos wbase buf bufsize mode CK) ->
  Z.land (bv_unsigned flags) 8 = 0 ->
  (0 <= buf) -> (buf + bufsize < 2^64) -> (0 <= bufsize) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word) (m' : mem),
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(bv_unsigned a0, bv_unsigned a0 + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
               /\ rw_cells psegs m' (bv_unsigned a0) (snfile_cells flags (buf + bufsize) buf buf buf bufsize mode' CK))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 TOWRITE) fc None m (seg_rom psegs)).
Proof.
  intros until CK. intros FC NOWR B0 BHI BS0 MI. unfold TOWRITE.
  pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size snfile_cells csize Nat.add] in FB.
  set (Fp := bv_unsigned a0) in *.
  replace a0 with (Z_to_bv 64 Fp) by (unfold Fp; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(Fp, Fp + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold snfile_cells in FC.
  assert (FL8 : Z.land (bv_unsigned (zx32 flags)) 8 = 0%Z).
  { unfold zx32. rewrite unsigned_lit by (pose proof (Z.mod_pos_bound (bv_unsigned flags) (2^32) ltac:(lia)); lia).
    rewrite <- Z.land_ones by lia.
    rewrite <- Z.land_assoc. change (Z.land (Z.ones 32) 8) with 8%Z. exact NOWR. }
  do 5 zs. rewrite FL8. zs. zs. if_lit.
  do 10 zs.
  apply evt_done. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  unfold snfile_cells. match goal with H : rw_cells _ _ Fp _ |- _ => first [exact H | let t := type of H in idtac "FC:" t; fail] end.
Qed.

(* ================================================================= *)
(** ** The memory sink *)
(* ================================================================= *)
Section SnSink.
  (** [Fp]: the FILE (= vsnprintf's sp); [D]: the destination; [n0]: its capacity in characters
      (vsnprintf's n - 1: the NUL always fits); [vfrest]: the 272 bytes of vfprintf's frame above
      the lent buffer; [modew]: the FILE's mode word after __towrite. *)
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word).
  Definition SNB : Z := Fp - SNB_OFF.        (* the lent 80-byte buffer *)
  Definition SNCK : Z := Fp + 232.           (* the cookie {s, n} *)

  Definition SINK_sn (m : mem) (o : list Z) : Prop :=
    exists (flushed buffered : list Z) (junkB junkD : list byte),
      o = flushed ++ buffered
      /\ Forall (fun c => 0 <= c < 256) o
      /\ zlength buffered <= 80
      /\ rw_cells psegs m Fp (snfile_cells (Z_to_bv 64 0) (SNB + 80) (SNB + zlength buffered) SNB SNB 80 modew SNCK)
      /\ rw_cells psegs m SNB [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]
      /\ (let k := Z.min (zlength flushed) n0 in
          rw_cells psegs m SNCK [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
          /\ rw_cells psegs m D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD])
      /\ rw_cells psegs m (Fp - 272) vfrest /\ Z.of_nat (cells_size vfrest) = 272
      /\ 0 <= n0 /\ 0 < D /\ D + n0 + 1 <= 2^47 /\ GLOBALS_TOP + SNB_OFF <= Fp /\ Fp + 248 <= 2^47
      /\ Fp + 248 <= D.                     (* the destination lies above the FILE and its cookie (both call sites) *)

  (** the three footprint intervals of F_printf_iface §1b for this sink *)
  Definition SN_B : Z := Fp - SNB_OFF.
  Definition SN_BS : Z := SNSPAN.
  Definition SN_DS : Z := n0 + 1.

  Lemma sn_sink_frame : sink_frame_stmt3 Fp SN_B SN_BS D SN_DS SINK_sn.
  Proof.
    unfold sink_frame_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF. intros W m m' o HS MU WM D1 D2 D3.
    destruct HS as (flushed & buffered & junkB & junkD & Eo & RNG & LB & FC & BUF & CKD & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0) by (unfold zlength in Ek; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
    unfold zlength in *.
    exists flushed, buffered, junkB, junkD. unfold zlength.
    split; [exact Eo|]. split; [exact RNG|]. split; [exact LB|].
    unfold SNB, SNCK, SNB_OFF in *.
    split. { eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size snfile_cells csize Nat.add]; lia | cbn [cells_size snfile_cells csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { cbv zeta. rewrite <- Ek. split.
             - eapply rw_cells_transport; [exact CKC | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
             - eapply rw_cells_transport; [exact DST | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D3 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | lia | lia]. }
    repeat (split; [first [exact VFL | lia]|]). lia.
  Qed.

  Lemma sn_sink_flags : sink_flags_stmt Fp SINK_sn.
  Proof.
    unfold sink_flags_stmt. intros m o (flushed & buffered & junkB & junkD & _ & _ & _ & FC & _).
    exists (Z_to_bv 8 0). split; [|reflexivity].
    pose proof (snfile_cells_flags_byte _ _ _ _ _ _ _ _ _ _ FC) as F1. rewrite unsigned_lit in F1 by lia. exact F1.
  Qed.

  (** the caller's sp: out() is reached from printf_core under vfprintf under vsnprintf, so the FILE
      (vsnprintf's frame) lies at least vfprintf's frame above it *)
  Definition TOPOK_sn (sp : Z) : Prop := sp + VF_FRAME <= Fp.
  Lemma sn_topok : topok_stmt TOPOK_sn.
  Proof. unfold topok_stmt, TOPOK_sn. intros. lia. Qed.
End SnSink.
