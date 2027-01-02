(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_x1 (=         gen_twin_r5): made again from the plain text ZL2L/RtSysWU.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2L.RtSysWU — musl's read wrapper in the round-trip plain image at the read node's whole count range
      (            ,           ;           s2, for ZL2L/RtFileC and RtM2UFileDefs r2).  NEW.

    [read_specW]: unit-d's W5P/P/Drv_sys [read_spec] (e15d5340, pkg-clicap-ud-r2) with read's count bound
    [0 < count <= 2^24] (the compress driver's context) widened to [0 < count <=           ], Lib/Nodes' [at_node]
    domain of NRead (l.326; the descriptor bound [3 <= fd < 2^32] is that domain too, kept).  The proof body is
    Drv_sys's, word for word; Drv_sys's post and helper lemmas are used as they are. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Drv_sys.

Local Notation psegs := RtImageU.rtu_psegs.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope Z_scope.
Open Scope bv_scope.

(** read(fd, buf, count) at the read node's whole domain: [3 <= fd < 2^32], [0 < count <=           ] *)
Lemma read_specW : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (0 < count <= 0x7ffff000)%Z ->
  (bv_unsigned a1 + count <= 2^63 - 1)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epost (read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_read)) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST DST ERR MI -> -> FD CNT TSM LO SEP1 SEP2 SEP3 TP.

  pose proof (rw_cells_below _ _ _ _ MI DST ltac:(cbn; lia)) as TOP47.
  cbn [cells_size csize] in TOP47. unfold UTOP in TOP47. rewrite Nat.add_0_r, Z2Nat.id in TOP47 by lia.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (bv_unsigned a1, bv_unsigned a1 + Z.of_nat (Z.to_nat count));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_read_Some in Hdec; [|lia].
  destruct ans as [e|bs].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    finish; lia.
  - destruct Hdec as [-> Hlen]. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    finish; lia.
Qed.

(** ** getcwd(buf, 2) at a buffer [B] that is not NULL (the round-trip harness's call)

    musl's getcwd: a 48-byte frame with the stack protector, then the variable-length array tmp[buf ? 1 : PATH_MAX]
    (16 bytes here) allocated with a one-page       (a store 4144 bytes below the caller's sp); the getcwd syscall
    on (B, 2) and __syscall_ret; a refusal answers NULL with the syscall's errno; a delivered string answers NULL
    with errno ENOENT when it is empty or does not start with '/', else B.  The answers that decode are Lib/Decode's
    [dec_read B 2]. *)
Definition getcwd_entry := (symaddr Symbols.Ubsan.s_getcwd)%Z.

(** a non-negative word below 2^63 is its own signed value *)
Lemma gc_signed_small : forall z, (0 <= z < 2 ^ 63)%Z -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z. change (2 ^ 64 `div` 2)%Z with (2 ^ 63)%Z.
  rewrite (Z.mod_small z) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Definition getcwd_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bw : word) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte) (a : read_ans)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 4144, bv_unsigned sp); (bv_unsigned bw, bv_unsigned bw + 2);
              (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => a0 = Z_to_bv 64 0 /\ rw_cells rsegs m' (bv_unsigned bw) [CB 2 junk]
                    /\ rw_cells rsegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells rsegs m' (bv_unsigned bw)
                        [CB (length bs) bs; CB (2 - length bs) (skipn (length bs) junk)]
                      /\ ((a0 = Z_to_bv 64 0 /\ rw_cells rsegs m' (errno_addr tp) [C4 (Z_to_bv 64 2)])
                          \/ (a0 = bw /\ rw_cells rsegs m' (errno_addr tp) [C4 errv]))
       end.

Lemma getcwd_spec2 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m (junk : list byte) (errv canary : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (bv_unsigned a0) [CB 2 junk] ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells rsegs m ssp_guard [C8 canary] ->
  mem_inv rsegs m ->
  a1 = Z_to_bv 64 2 ->
  (bv_unsigned sp <= bv_unsigned a0)%Z -> (bv_unsigned a0 + 2 <= 2 ^ 63)%Z ->
  (lo <= bv_unsigned sp - 4144)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 4144 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + 2 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 4144)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NGetcwd (bv_unsigned a0) 2) (dec_read (bv_unsigned a0) 2))
       (epost (getcwd_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_getcwd)) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST DST ERR GOT SSP MI -> SPB BTOP LO SEP1 SEP2 SEP3 SEP4 SEP5 TP.
  unfold got_ssp, ssp_guard in *.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (rw_cells_below _ _ _ _ MI DST ltac:(cbn; lia)) as TOP47.
  cbn [cells_size csize] in TOP47. unfold UTOP in TOP47.
  pose proof (munch_refl [(bv_unsigned sp - 4144, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + 2);
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 64%nat ST.
  carve_frame 4080%nat ST.
  (* the frame, the stack protector's word, buf is not NULL *)
  step. step. change (Z_to_le_bytes 8 0) with (le8 (Z_to_bv 64 0)). mem_after_store.
  do 13 step. if_cases K1; zify_cond K1; [exfalso; lia|].
  (* the page       below the frame; tmp[] is 16 bytes *)
  do 3 step.
  replace (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) - 16)%Z
    with (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) + -16)%Z by lia.
  replace (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) - 4096)%Z
    with (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) + -4096)%Z by lia.
  rewrite !unsigned_Z_to_bv_add.
  replace (bv_unsigned sp + -48 + -16)%Z with (bv_unsigned sp + -64)%Z by lia.
  replace (bv_unsigned sp + -48 + -4096)%Z with (bv_unsigned sp + -4144)%Z by lia.
  step. change (Z_to_le_bytes 8 0) with (le8 (Z_to_bv 64 0)). mem_after_store.
  step. if_cases K2.
  { exfalso. unfold bv_lts in K2. apply Z.ltb_lt in K2. rewrite !gc_signed_small in K2 by lia. lia. }
  step. release_frame FR0 ST (bv_unsigned sp - 64)%Z.
  do 2 step. if_cases K3; zify_cond K3; [exfalso; lia|].
  do 3 step. if_false.
  do 3 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_read_Some in Hdec; [|lia].
  destruct ans as [e|bs].
  - (* a refusal: NULL, errno the syscall's *)
    destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    step. if_true. do 2 step.
    do 3 step. if_false. do 9 step. release_frame FR ST (bv_unsigned sp).
    unfold getcwd_post. sys_finish; first [reflexivity | lia].
  - destruct Hdec as [-> Hlen]. sys_nret.
    step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. if_cases K4.
    { exfalso. unfold bv_lts in K4. apply Z.ltb_lt in K4. rewrite !gc_signed_small in K4 by lia. lia. }
    step. if_cases K5.
    + (* an empty string: NULL, errno ENOENT *)
      do 8 step. do 3 step. if_false. do 9 step. release_frame FR ST (bv_unsigned sp).
      unfold getcwd_post. sys_finish; first [reflexivity | lia | (left; split; [reflexivity| assumption])].
    + (* one or two bytes: buf when the first is '/', else NULL with errno ENOENT *)
      destruct bs as [|b0 [|b1 [|b2 bs'']]];
        [exfalso; vm_compute in K5; discriminate K5| | | exfalso; cbn [length] in *; lia].
      all: cbn [length Nat.sub skipn] in *.
      all: do 3 step; if_cases Hslash;
        [ (* not '/': NULL, errno ENOENT *)
          do 8 step; do 3 step; if_false; do 9 step; release_frame FR ST (bv_unsigned sp);
          unfold getcwd_post; sys_finish; first [reflexivity | lia | (left; split; [reflexivity| assumption])]
        | (* '/': buf *)
          step; if_cases K6;
          [| exfalso; apply Bool.negb_false_iff in K6; unfold bv_eqb in K6; apply Z.eqb_eq in K6;
             rewrite unsigned_lit in K6 by lia; lia];
          do 3 step; if_false; do 9 step; release_frame FR ST (bv_unsigned sp);
          unfold getcwd_post; sys_finish; first [reflexivity | lia | (right; split; [reflexivity| assumption])] ].
Qed.

(** ** fstat(fd, st) of a descriptor [0 <= fd] (the round-trip harness's call)

    musl's fstat tail-calls fstatat(fd, "", st, AT_EMPTY_PATH): a 192-byte frame with the stack protector; with
    [0 <= fd], the flag AT_EMPTY_PATH and the empty name it issues the fstat syscall on the kernel's struct stat in
    its own frame ([kb], 160 bytes below the caller's sp) and, when that succeeds, copies the members out to [st]
    (zero at the two padding members and the unused tail); then __syscall_ret.  A refusal answers -1 with the
    syscall's errno.  EBADF does not decode: musl's fstatat answers it with more syscalls (fcntl, fstatat with
    AT_EMPTY_PATH, the /proc/self/fd name), which this one node does not describe. *)
Definition fstat_entry := (symaddr Symbols.Ubsan.s___fstat)%Z.

Inductive fstat_ans : Type := FsErr (e : Z) | FsData (bs : list byte).

Definition dec_fstat_raw (kb : Z) (rsp : resp) : option fstat_ans :=
  match rsp with
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => if (e =? LinuxProcessSemantics.LinuxProcessSem.State.EBADF)%Z then None else Some (FsErr e)
      | None => None
      end
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [(a, bs)] [] [] [] [] =>
      if bv_eqb a (Z_to_bv 64 kb) && (bv_unsigned r =? 0)%Z && (Z.of_nat (length bs) =? 128)%Z
      then Some (FsData bs) else None
  | _ => None
  end.

Lemma dec_fstat_raw_Some : forall kb rsp a, dec_fstat_raw kb rsp = Some a ->
  match a with
  | FsErr e => rsp = efferr e /\ (1 <= e <= 4095)%Z /\ e <> 9%Z
  | FsData bs => rsp = LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 0) [(Z_to_bv 64 kb, bs)]
                         [] [] [] []
                 /\ length bs = 128%nat
  end.
Proof.
  intros kb [r ws zs us cs ci] a H. unfold dec_fstat_raw in H.
  destruct ws as [|[a0 bs] [|? ?]]; try discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (errno_of r) as [e|] eqn:E; [|discriminate].
    destruct (Z.eqb_spec e LinuxProcessSemantics.LinuxProcessSem.State.EBADF) as [_|NE]; [discriminate|].
    inversion H; subst. apply errno_of_Some in E as [-> He]. split; [reflexivity|]. split; [exact He|].
    exact NE.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (bv_eqb a0 (Z_to_bv 64 kb)) eqn:E1; [|discriminate].
    destruct (Z.eqb_spec (bv_unsigned r) 0) as [R0|]; [|discriminate].
    destruct (Z.eqb_spec (Z.of_nat (length bs)) 128) as [L|]; [|discriminate].
    cbn [andb] in H. inversion H; subst. unfold bv_eqb in E1. apply Z.eqb_eq in E1. apply bv_eq in E1. subst a0.
    split; [|lia]. f_equal. apply bv_eq. rewrite R0. rewrite unsigned_lit by lia. reflexivity.
Qed.

(** *** byte lemmas for the struct stat copy *)

(** [Z_to_le_bytes] inverts [bytes_le_to_Z] at the list's own length *)
Lemma Z_to_le_bytes_of_le : forall l : list byte, Z_to_le_bytes (length l) (bytes_le_to_Z l) = l.
Proof.
  induction l as [|b l IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  assert (H8 : (2 ^ 8 = 256)%Z) by reflexivity.
  change (2 ^ Z.of_N 8)%Z with (2 ^ 8)%Z in Hb.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap8_mod.
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (Z.testbit_neg_r _ (i - 8)) by lia. apply orb_false_r.
    + rewrite Z.mod_pow2_bits_high by lia.
      rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z l) 8)) 8) with (bytes_le_to_Z l); [exact IH|].
    apply Z.bits_inj'. intros i Hi. rewrite Z.shiftr_spec by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
    replace (i + 8 - 8)%Z with i by lia.
    rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma bytes_le_to_Z_nonneg : forall l : list byte, (0 <= bytes_le_to_Z l)%Z.
Proof.
  induction l as [|b l IH]; cbn [bytes_le_to_Z]; [lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb.
  apply Z.lor_nonneg. split; [lia| apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma le8_rt : forall l : list byte, length l = 8%nat -> le8 (le_bytes_to_word l) = l.
Proof.
  intros l Hl. unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z.
  rewrite Z_to_le_bytes_mod by lia. pose proof (Z_to_le_bytes_of_le l) as E. rewrite Hl in E. exact E.
Qed.

Lemma le4_rt_wz : forall l : list byte, length l = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof.
  intros l Hl. unfold le4. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z.
  rewrite Z_to_le_bytes_mod by lia. pose proof (Z_to_le_bytes_of_le l) as E. rewrite Hl in E. exact E.
Qed.

Lemma le4_bound : forall l : list byte, length l = 4%nat -> (0 <= bytes_le_to_Z l < 2 ^ 32)%Z.
Proof.
  intros l Hl. pose proof (bytes_le_to_Z_nonneg l) as N.
  pose proof (bytes_le_to_Z_of_le_bytes 4 (bytes_le_to_Z l) N) as E.
  pose proof (Z_to_le_bytes_of_le l) as R. rewrite Hl in R. rewrite R in E.
  change (2 ^ (8 * Z.of_nat 4))%Z with (2 ^ 32)%Z in E.
  rewrite E. apply Z.mod_pos_bound. reflexivity.
Qed.

(** cells with the same bytes describe the same memory *)
Lemma rw_cells_recell : forall segs m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[Hwf Hb] Hw] Hwf' Hbe.
  split; [split; [exact Hwf'| rewrite Hbe; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbe, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma rw_cells_drop0 : forall segs m A n bs x, rw_cells segs m A [CB n bs; CB 0 x] -> rw_cells segs m A [CB n bs].
Proof.
  intros segs m A n bs x H. pose proof H as [[[W1 [W2 _]] _] _]. cbn [cell_wf] in W1, W2.
  destruct x as [|? ?]; [|cbn in W2; discriminate W2].
  eapply rw_cells_recell; [exact H| |].
  - cbn. split; [exact W1| exact I].
  - cbn. rewrite !app_nil_r. reflexivity.
Qed.

Lemma fs_join : forall (n k k' : nat) (bs : list byte), k' = (k + n)%nat ->
  firstn n (skipn k bs) ++ skipn k' bs = skipn k bs.
Proof. intros n k k' bs ->. rewrite Nat.add_comm, <- skipn_skipn. apply firstn_skipn. Qed.

(** the kernel's struct stat [bs] as the cells musl's copy reads: the eight-byte members as words, st_blksize as a
    four-byte word, the padding and the unused tail as bytes *)
Definition kw (bs : list byte) (k : nat) : word := le_bytes_to_word (firstn 8 (skipn k bs)).
Definition kw4 (bs : list byte) (k : nat) : word := Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn k bs))).

Definition kcells (bs : list byte) : list cell :=
  [C8 (kw bs 0); C8 (kw bs 8); C8 (kw bs 16); C8 (kw bs 24); C8 (kw bs 32); CB 8 (firstn 8 (skipn 40 bs));
   C8 (kw bs 48); C4 (kw4 bs 56); CB 4 (firstn 4 (skipn 60 bs)); C8 (kw bs 64); C8 (kw bs 72); C8 (kw bs 80);
   C8 (kw bs 88); C8 (kw bs 96); C8 (kw bs 104); C8 (kw bs 112); CB 8 (skipn 120 bs)].

Lemma kcells_ok : forall segs m A bs, length bs = 128%nat -> rw_cells segs m A [CB 128 bs] ->
  rw_cells segs m A (kcells bs).
Proof.
  intros segs m A bs HL H. eapply rw_cells_recell; [exact H| |].
  - unfold kcells. cbn [cells_wf cell_wf]. rewrite !firstn_length, !skipn_length, HL.
    repeat split; try reflexivity.
  - unfold kcells, kw, kw4. cbn [cells_bytes cbytes].
    rewrite !le8_rt, !le4_rt_wz by (rewrite firstn_length, skipn_length, HL; reflexivity).
    rewrite !app_nil_r.
    rewrite (fs_join 8 112 120), (fs_join 8 104 112), (fs_join 8 96 104), (fs_join 8 88 96), (fs_join 8 80 88),
      (fs_join 8 72 80), (fs_join 8 64 72), (fs_join 4 60 64), (fs_join 4 56 60), (fs_join 8 48 56),
      (fs_join 8 40 48), (fs_join 8 32 40), (fs_join 8 24 32), (fs_join 8 16 24), (fs_join 8 8 16),
      (fs_join 8 0 8) by reflexivity.
    reflexivity.
Qed.

(** after the copy: st_mode (four bytes at 16) as a C4 cell *)
Lemma st_mode_cells : forall segs m A x0 x8 rest bs, length bs = 128%nat -> cells_size rest = 104%nat ->
  rw_cells segs m A (C8 x0 :: C8 x8 :: C8 (kw bs 16) :: rest) ->
  exists j1 j2, rw_cells segs m A [CB 16 j1; C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 bs)))); CB 108 j2].
Proof.
  intros segs m A x0 x8 rest bs HL HR H.
  pose proof H as [[[_ [_ [_ WR]]] _] _].
  assert (CORE : le4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 bs)))) ++ skipn 4 (le8 (kw bs 16))
                 = le8 (kw bs 16)).
  { rewrite le4_rt_wz by (rewrite firstn_length, skipn_length, HL; reflexivity).
    unfold kw. rewrite le8_rt by (rewrite firstn_length, skipn_length, HL; reflexivity).
    replace (firstn 4 (skipn 16 bs)) with (firstn 4 (firstn 8 (skipn 16 bs))) by (rewrite firstn_firstn; reflexivity).
    apply firstn_skipn. }
  exists (le8 x0 ++ le8 x8), (skipn 4 (le8 (kw bs 16)) ++ cells_bytes rest).
  eapply rw_cells_recell; [exact H| |].
  - cbn [cells_wf cell_wf]. rewrite !app_length, skipn_length, !length_le8, (cells_bytes_length rest WR), HR.
    repeat split; try reflexivity.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    rewrite <- (app_assoc (le8 x0) (le8 x8)). f_equal. f_equal.
    rewrite (app_assoc (le4 _) (skipn 4 (le8 (kw bs 16)))). f_equal. exact CORE.
Qed.

(** a struct the callee left as it was, in the same form *)
Lemma cb128_mode : forall segs m A junk, rw_cells segs m A [CB 128 junk] ->
  exists j1 j2, rw_cells segs m A [CB 16 j1; C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 junk)))); CB 108 j2].
Proof.
  intros segs m A junk H. pose proof H as [[[HL _] _] _]. cbn [cell_wf] in HL.
  exists (firstn 16 junk), (skipn 20 junk).
  eapply rw_cells_recell; [exact H| |].
  - cbn [cells_wf cell_wf]. rewrite firstn_length, skipn_length, HL. repeat split; try reflexivity.
  - cbn [cells_bytes cbytes]. rewrite le4_rt_wz by (rewrite firstn_length, skipn_length, HL; reflexivity).
    rewrite !app_nil_r. rewrite (fs_join 4 16 20) by reflexivity. apply firstn_skipn.
Qed.

(** a [bne] on the sign-extended errno result that falls through would need the result to equal the other side *)
Local Ltac kill_ne K :=
  exfalso; rewrite ?sextw_errno in K by lia; apply Bool.negb_false_iff in K; unfold bv_eqb in K;
  apply Z.eqb_eq in K; rewrite ?unsigned_errno_ret in K by lia;
  try change (bv_unsigned (Z_to_bv 64 (-9))) with (2 ^ 64 - 9)%Z in K;
  try change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in K;
  lia.

Definition fstat_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (SB : Z) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte) (a : fstat_ans)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (SB, SB + 128); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ match a with
       | FsErr e => a0 = Z_to_bv 64 (-1) /\ rw_cells rsegs m' SB [CB 128 junk]
                    /\ rw_cells rsegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | FsData bs => a0 = Z_to_bv 64 0 /\ rw_cells rsegs m' (errno_addr tp) [C4 errv]
                      /\ exists j1 j2, rw_cells rsegs m' SB
                           [CB 16 j1; C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 bs)))); CB 108 j2]
       end.

Lemma fstat_spec2 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m (fd SB : Z) (junk : list byte) (errv canary : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m SB [CB 128 junk] ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells rsegs m ssp_guard [C8 canary] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 SB ->
  (3 <= fd < 2 ^ 31)%Z ->
  (bv_unsigned sp <= SB)%Z -> (SB + 128 <= 2 ^ 63)%Z -> (SB mod 8 = 0)%Z ->
  (lo <= bv_unsigned sp - 208)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 208 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SB + 128 <= errno_addr tp \/ errno_addr tp + 4 <= SB)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 208)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NFstat fd (bv_unsigned sp - 160)) (dec_fstat_raw (bv_unsigned sp - 160)))
       (epost (fstat_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SB junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___fstat)) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST DST ERR GOT SSP MI -> -> FD SPB SBT SAL LO SEP1 SEP2 SEP3 SEP4 SEP5 TP.
  unfold got_ssp, ssp_guard in *.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (rw_cells_below _ _ _ _ MI DST ltac:(cbn; lia)) as TOP47.
  cbn [cells_size csize] in TOP47. unfold UTOP in TOP47.
  pose proof (munch_refl [(bv_unsigned sp - 208, bv_unsigned sp); (SB, SB + 128);
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  replace (bv_unsigned sp - 160)%Z with (bv_unsigned sp + -160)%Z by lia.
  apply impl_enode.
  carve_frame 32%nat ST.
  carve_frame 128%nat ST.
  carve_frame 32%nat ST.
  (* fstat: 0 <= fd, the tail call *)
  step. if_cases K0.
  { exfalso. unfold bv_lts in K0. apply Z.ltb_lt in K0. rewrite !gc_signed_small in K0 by lia. lia. }
  do 5 step.
  (* fstatat: the frame, the stack protector's word, 0 <= fd, AT_EMPTY_PATH, the empty name *)
  do 9 step.
  step. if_cases K1.
  { exfalso. unfold bv_lts in K1. apply Z.ltb_lt in K1. rewrite !gc_signed_small in K1 by lia. lia. }
  do 2 step. if_cases Kc; [vm_compute in Kc; discriminate Kc|].
  do 2 step. if_cases Kz; [|vm_compute in Kz; discriminate Kz].
  do 4 step.
  step_ecall.
  split.
  { at_node_solve. all: unfold Uapi.STAT_SIZE.
    all: first [ lia
               | lazymatch goal with |- wr_at ?segs ?m ?A ?n =>
                   match goal with H : rw_cells segs m A ?cs |- _ =>
                     apply (rw_cells_wr_at segs m A cs n H); cbn [cells_size csize]; lia end end ]. }
  intros rsp ans Hdec. apply dec_fstat_raw_Some in Hdec.
  destruct ans as [e|bs].
  - (* a refusal other than EBADF: -1, errno the syscall's *)
    destruct Hdec as [-> [He HE9]]. unfold efferr, eff0. sys_nret.
    do 3 step. if_cases K2; [| kill_ne K2].
    do 2 step. if_cases K3; [| kill_ne K3].
    do 2 step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite ?sextw_errno in * by lia. rewrite errno_of_errno_ret in * by lia.
    do 3 step. if_false.
    do 6 step.
    release_frame FR1 ST (bv_unsigned sp + -160)%Z. release_frame FR0 ST (bv_unsigned sp + -32)%Z.
    release_frame FR ST (bv_unsigned sp).
    unfold fstat_post. sys_finish; first [reflexivity | lia].
  - (* a struct stat: copied out member by member, 0 *)
    destruct Hdec as [-> HL]. sys_nret.
    rewrite HL in FR0. cbn [Nat.sub] in FR0. apply rw_cells_drop0 in FR0. apply (kcells_ok _ _ _ bs HL) in FR0.
    unfold kcells in FR0.
    do 3 step. if_cases K2; [| vm_compute in K2; discriminate K2].
    do 2 step. if_cases K3; [vm_compute in K3; discriminate K3|].
    step.
    (* the fourteen loads from the kernel's struct, then the stores to st *)
    do 14 step.
    do 5 step.
    step. change (Z_to_le_bytes 8 0) with (le8 (Z_to_bv 64 0)). mem_after_store.
    step.
    step.
    step.
    do 7 step.
    step. change (Z_to_le_bytes 8 0) with (le8 (Z_to_bv 64 0)). mem_after_store.
    pose proof (fun HR => st_mode_cells _ _ _ _ _ _ bs HL HR DST) as STM.
    destruct (STM eq_refl) as (j1 & j2 & DSTm). clear STM DST.
    do 2 step. call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite ?sextw_small in * by lia. rewrite errno_of_lit in * by lia.
    do 3 step. if_false.
    do 6 step.
    release_frame FR1 ST (bv_unsigned sp + -160)%Z. release_frame FR0 ST (bv_unsigned sp + -32)%Z.
    release_frame FR ST (bv_unsigned sp).
    unfold fstat_post. sys_finish; first [reflexivity | lia | (do 2 eexists; exact DSTm)].
Qed.
