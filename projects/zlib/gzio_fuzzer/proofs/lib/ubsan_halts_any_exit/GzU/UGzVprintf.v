(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzVprintf — U4, gzvprintf's contract on gzio_fuzzer's UBSan image ([usegs]), from
    GzC3.PGzVprintf (c3)

    gzvprintf (UBSan 0x1e1dc) does what the plain build's does: NULL and not-writing handles return -2; gz_init when
    [size] is 0; gz_zero for a pending seek; [next = next_in + avail_in], [next[size-1] = 0], vsnprintf(next, size,
    format, va); a zero or truncated result returns 0; otherwise [avail_in] and [x.pos] grow by the length, and once
    [avail_in] reaches [size], gz_comp and memmove the rest down.  The UBSan build differs in shape:
    - the frame is made before the NULL test (every return goes through 0x1e36c, [mv a0, a3]);
    - the handle's alignment is checked after the NULL test ([UTrap.handle_align]);
    - pointer arithmetic is checked: [next_in - in] (both or neither NULL, no signed overflow), [next_in + avail_in],
      [next + size - 1] (twice), [in + size] for memmove's source, and [x.pos + len] for signed overflow.  Each check
      holds by the handle's ranges ([in] positive, below 2^63, [2 * size] long; the pending input inside it).
    So the plain walk's junctions ([vp_at]: the frame, the registers a code point needs, the handle and the world)
    sit at the UBSan code's points, and [vp_at] reads a1 and a2 too.  vsnprintf's and memmove's contracts are
    GzC3/GzPrintf's [vsn_call] / [mmv_call] at [usegs] and the UBSan link ([vsn_call_u], [mmv_call_u]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzPrintf GzVFrame GzVLists.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzPrintf UGzVacateS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WErr14.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** GzC3/GzPrintf's [vsn_call] and [mmv_call] at [usegs] and the UBSan link's vsnprintf / memmove. *)
Section CalleesU.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (vsn_stk mmv_stk : Z).

Definition vsn_call_u : Prop :=
  forall (O : list (ptr * Z)) (D n Fm VA : Z) (bs fmt : list Z) (slots : list word) (args : list gz_arg)
         (out : list Z) (Kx : list (Z * Z)),
  1 <= n < 2 ^ 31 -> zlen bs = n -> gvsnprintf gops fmt args = Some out -> vsn_shape fmt args ->
  zlen out <= SN_TEXT_MAX ->
  (exists p k, In (p, k) O /\ addr p <= D /\ D + n <= addr p + k) ->
  disj_all [(D, D + n)] Kx ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) Kx ->
  call_contract usegs env frame (gzio_xcallee_pc_u XVsnprintf) vsn_stk O (gret gops out) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       u8arr usegs m D (gz_bytes bs) /\ a0 = wz D /\ a1 = wz n
       /\ fmt_in usegs m Fm VA fmt /\ a2 = wz Fm /\ a3 = wz VA /\ vargs usegs m (bv_unsigned sp) VA slots args)
    (fun r _ m' a0' =>
       a0' = gzw (zlen r)
       /\ u8arr usegs m' D (gz_bytes (lput bs 0 (firstn (Z.to_nat (Z.min (zlen r) (n - 1))) r ++ [0])))).

Definition mmv_call_u : Prop :=
  forall (O : list (ptr * Z)) (Dst Src n : Z) (dst src : list Z) (Kx : list (Z * Z)),
  0 <= n < 2 ^ 32 -> zlen dst = n -> zlen src = n -> Dst + n <= Src \/ Src + n <= Dst ->
  (exists p k, In (p, k) O /\ addr p <= Dst /\ Dst + n <= addr p + k) ->
  disj_all [(Dst, Dst + n)] Kx ->
  call_contract usegs env frame (gzio_xcallee_pc_u XMemmove) mmv_stk O (gret gops tt) [] Kx (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       u8arr usegs m Dst (gz_bytes dst) /\ bytes_at usegs m Src (gz_bytes src)
       /\ a0 = wz Dst /\ a1 = wz Src /\ a2 = wz n)
    (fun _ _ m' a0' => a0' = wz Dst /\ u8arr usegs m' Dst (gz_bytes src)).
End CalleesU.

(* sb zero, next[size - 1] = 0: the stored byte, a literal, as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 (Z_to_bv 64 0) => constr:(C1 (Z_to_bv 8 0))
  end.

(* UBSan's nullness checks ([snez] / [seqz] of two pointers, [xor]ed, then [beqz] to the trap) leave a trap case
   like [Z.lxor (Z.b2z (0 <? p)) (Z.b2z (q <? 1)) = 0]: split the comparisons, compute, then lia *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
(* [~next < size - 1] ([not], then [bltu] to the trap): the complement as a difference, the 32-bit mask as a mod *)
Local Ltac utrap_not K :=
  exfalso; rewrite zb_lxor_ones in K by lia;
  try (change 4294967295 with (Z.ones 32) in K; rewrite Z.land_ones in K by lia); lia.
(* a signed-overflow check whose words the stepper masks with [Z.land _ (2^64 - 1)]: the mask as a mod, then
   UTrap's [slt_norm] *)
Lemma land_ones64_u : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones32_u : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
(* the masks as mods, a complement as a difference *)
Local Ltac upre K :=
  unfold POS_MAX in *; rewrite ?land_ones64_u, ?land_ones32_u in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
(* a wrap check on masked words ([add], then [bltu] to the trap) *)
Local Ltac utrap_lin K := exfalso; upre K; lia.
(* the pointer-difference check ([sub], [sltu], [slti], [xor], [xori], then [beqz]): the masks as mods, the signed
   flips undone, every comparison split, the bits computed, then lia *)
Local Ltac utrap_all K :=
  exfalso; upre K;
  repeat match type of K with
  | context [Z.lxor (?v mod 18446744073709551616) 9223372036854775808] => rewrite (slt_sign v) in K by lia
  | context [Z.lxor ?v 9223372036854775808] => rewrite (slt_sign_nn v) in K by lia
  end;
  revert K; repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Local Ltac ubrx K :=
  brf K; try first [utrap_close K | utrap_cmp K | utrap_not K | utrap_slt K | utrap_lin K | utrap_all K].

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** The fields' C ranges survive clearing [seek]. *)
Lemma gz_ok_seek0_c3 : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> gz_ok (set_skip14 0 g).
Proof. intros ptr DS IS g H. unfold gz_ok in *. unfold set_skip14, set_seek, set_skip. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

Section V.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (vsn_stk mmv_stk : Z).
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis Hzri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hinit : gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hzero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hcomp : gz_comp_stmt2 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hvsn : vsn_call_u gops addr env frame vsn_stk.
Hypothesis Hmmv : mmv_call_u gops addr env frame mmv_stk.
Hypothesis Hstk_init : 48 + stack_of FGz_init <= stack_of FGzvprintf.
Hypothesis Hstk_zero : 48 + stack_of FGz_zero <= stack_of FGzvprintf.
Hypothesis Hstk_comp : 48 + stack_of FGz_comp <= stack_of FGzvprintf.
Hypothesis Hstk_vsn : 48 + vsn_stk <= stack_of FGzvprintf.
Hypothesis Hstk_mmv : 48 + mmv_stk <= stack_of FGzvprintf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hvsn_nn : 0 <= vsn_stk.
Hypothesis Hmmv_nn : 0 <= mmv_stk.
(* gz_error (0x1e87c, 0x1e954, 0x1eab8) and the second
   vacate's call of gz_vacate (0x1ea74; GzU/UGzVacateS's contract, its budget [vac_stk]) *)
Variable vac_stk : Z.
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hvac : gz_vacate_stmt_u gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok vac_stk.
Hypothesis Hstk_err : 48 + stack_of FGz_error <= stack_of FGzvprintf.
Hypothesis Hstk_vac : 48 + vac_stk <= stack_of FGzvprintf.
Hypothesis Hvac_nn : 0 <= vac_stk.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** What gzvprintf does to the entry's handle [gE] so far: the mode and the fd kept, the position used grown by
    at most the text, x.pos not lowered ([GzContracts.gz_step] for 80). *)
Definition vp_rel (gE g : G) : Prop :=
  g_mode g = g_mode gE /\ g_fd g = g_fd gE /\ gz_used g <= gz_used gE + SN_TEXT_MAX /\ x_pos (g_x gE) <= x_pos (g_x g).

(** gzvprintf's post, for the entry's handle, registers and world. *)
Definition vp_Q (gE : G) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) : option G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => owned dblocks iblocks (fst r))
    (fun r s' m' a0' => res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX
                          file r s' m' a0').

(** gzvprintf inside its frame at [pc]: the entry's ra and s0..s3 in the frame, the other callee-saved
    registers as at entry, [Rr] what the code point needs of s0..s3 and a0..a3; the handle [g'] at [file], with
    [wr_c3] and [vp_rel] from the entry's [gE]; the world framed from the entry's, memory at and above the entry
    sp unchanged. *)
Definition vp_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (gE : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem) (jk : list byte),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  r18 r19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom usegs)
    /\ Rr r8 r9 r18 r19 a0 a1 a2 a3 a4 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ wr_c3 g' /\ vp_rel gE g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

(** After [size]'s check (and gz_init): at 0x1e250 with the handle (a0 and s0 the file, a1 the format, a2 the
    va_list), or at 0x1e368 with gz_init's error (a0 the file). *)
Definition vp_J1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (g : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1eae8
                        (fun r8 _ _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1e8c4
         (fun r8 r9 r18 _ _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ keeps_hd g (fst r).

(** [wr_c3] and [vp_rel] give the API's post for a write handle. *)
Lemma vp_res_api : forall gE g' (file v : Z) (s' : St) (m' : mem) (a0' : word),
  g_mode gE = GZ_WRITE -> wr_c3 g' -> vp_rel gE g' -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (Some g', v) s' m' a0' ->
  res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX file (Some g', v) s' m' a0'.
Proof using.
  intros gE g' file v s' m' a0' Hm Hwi (Em & Efd & Hu & Hx) Hv Hres.
  assert (Hm' : g_mode g' = GZ_WRITE) by (rewrite Em; exact Hm).
  pose proof (proj1 (wr_c3_api g' Hm') Hwi) as Ha.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; discriminate|].
  intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|]. split; lia.
Qed.

(** The epilogue (0x1e36c, [mv a0, a3]): restore, return [v] with the handle [g']. *)
Lemma vp_epi : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) v g'
                      s' ms',
  env c s m O0 sp tp lo -> bv_unsigned sp < 2 ^ 64 -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  g_mode gE = GZ_WRITE -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1eaec
        (fun _ _ _ _ _ _ _ a3 _ => a3 = gzw v) g' s' ms' ->
  evt usegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', v) s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hsp Hlo Hlo0 HmE Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & Ha3 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  subst a3.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  do 8 zstep.
  apply evt_done. unfold vp_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 48) with 48 in Hs2. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  apply (vp_res_api gE g' file v s' _ _ HmE Hwi Hvr Hv). split; [reflexivity | exact Hf].
Qed.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed
    from the entry, the saved registers and the memory at and above the entry sp unchanged. *)
Lemma vp_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W jk (ra s0 s1 s2 s3 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof using Hlaws client.
  intros until s3. intros Henv Hfr FR Hab Esp MU Hsub WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at the frame's sp: the client framed from the entry, the saved registers and the
    memory at and above the entry sp unchanged. *)
Lemma vp_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) jk (ra s0 s1 s2 s3 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -48)) [] ->
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof using Hlaws client env addr ptr.
  intros until s3. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** gz_init's or gz_zero's error (0x1e368, the file in a0): return the handle's err. *)
Lemma vp_err_exit : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g'
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo -> g_mode gE = GZ_WRITE ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1eae8
        (fun r8 _ _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) g' s' ms' ->
  evt usegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', g_err g') s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 HmE H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof H as H0.
  destruct H0 as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5 & t6 &
                  F' & fc' & m' & jk & -> & Hr8 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  subst r8.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. rewrite sx32_wz by lia.
  eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo | exact Hlo0 | exact HmE | lia |].
  unfold vp_at. do 24 eexists. split; [reflexivity|].
  split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
Qed.

(** After the seek check (and gz_zero): at 0x1e28c with the handle (a0 and s0 the file, a1 the format, a2 the
    va_list), or at 0x1e368 with gz_zero's error; on success, the position used not grown yet ([vp_j3] adds the
    text). *)
Definition vp_J2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1eae8
                        (fun r8 _ _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e8dc
         (fun r8 r9 r18 _ _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ g_mode (fst r) = GZ_WRITE /\ gz_used (fst r) <= gz_used gE
       /\ x_pos (g_x (fst r)) + SN_TEXT_MAX <= POS_MAX.

(** The address of a handle's [in] (0 before its allocation). *)
Definition in_addr (g : G) : Z := match b_ptr (g_in g) with Some p => addr p | None => 0 end.

(** GzWrite.gzvprintf (zlib 1.4) from [next] on, for the handle [g2] (next_in set). *)
Definition vp_body14 (fmt : list Z) (args : list gz_arg) (g2 : G) : M St (option G * Z) :=
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match gvsnprintf gops fmt args with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

(** The same after vsnprintf, for the handle [g3] ([in] holding the text) and the text's length. *)
Definition vp_tail14 (g3 : G) (len : Z) : M St (option G * Z) :=
  let nx := in_off g3 + s_ain (g_strm g3) in
  let sz := g_size g3 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget (b_data (g_in g3)) (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

Lemma vp_body_tail14 : forall fmt args g2 out, gvsnprintf gops fmt args = Some out ->
  vp_body14 fmt args g2
  = vp_tail14 (set_inb (lput (lset1 (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2) + g_size g2 - 1) 0)
                                    (in_off g2 + s_ain (g_strm g2)) 0)
                             (in_off g2 + s_ain (g_strm g2))
                             (firstn (Z.to_nat (Z.min (zlen out) (g_size g2 - 1))) out ++ [0])) g2) (zlen out).
Proof. intros fmt args g2 out H. unfold vp_body14, vp_tail14. rewrite H. reflexivity. Qed.

Lemma again_of_ok_c3 : forall g : G, gz_ok g -> in_int (g_again g).
Proof.
  intros g H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                             & _ & _ & H). exact H.
Qed.
Lemma srcin_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & Hs & _). exact Hs. Qed.
Lemma szw_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & _ & Hz). exact Hz. Qed.
Lemma fields_set_inb_c3 : forall (g : G) l inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> zlen l = zlen (b_data (g_in g)) ->
  gz_fields addr (set_inb l g) inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g l inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) El.
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 _)))))))).
  intros Hm. destruct (F9 Hm) as [Fa Fb]. split; [|exact Fb].
  intros Hs. specialize (Fa Hs). unfold set_inb, set_in. cbn [g_in b_data g_strm]. rewrite El. exact Fa.
Qed.
Lemma implM_mret_evt_c3 : forall {A} (a : A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM usegs (mret a) s Q ms -> evt usegs (Q a s) ms.
Proof using. intros A a s Q ms H. unfold implM, mret in H. exact H. Qed.

(** A one-byte cell as a byte array. *)
Lemma u8arr_of_C1_c3 : forall (m : mem) A b, rw_cells usegs m A [C1 b] -> u8arr usegs m A [b].
Proof using.
  intros m A b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma rw_C1_of_u8arr_c3 : forall (m : mem) A b, u8arr usegs m A [b] -> rw_cells usegs m A [C1 b].
Proof using.
  intros m A b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma rw_cells_hd_c3 : forall (m : mem) A c cs, rw_cells usegs m A (c :: cs) -> rw_cells usegs m A [c].
Proof using.
  intros m A c cs [[W B] R]. cbn [cells_wf cells_bytes cells_size] in W, B, R.
  apply bytes_at_app in B. destruct B as [B _]. destruct W as [W _].
  split; [split|].
  - cbn [cells_wf]. split; [exact W | exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size]. destruct R as (R1 & R2 & R3). split; [lia|]. split; [lia|]. intros i Hi. apply R3. lia.
Qed.

Lemma list_ext_c3 : forall {A} (l l' : list A), length l = length l' ->
  (forall i, (i < length l)%nat -> nth_error l i = nth_error l' i) -> l = l'.
Proof using.
  intros A l. induction l as [|a l IH]; intros [|b l'] E H; cbn in E; try discriminate; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). cbn in H. congruence.
  - apply IH; [lia|]. intros i Hi. apply (H (S i)). cbn. lia.
Qed.

(** Two 8-byte cells at one address hold one word. *)
Lemma rw_cells_C8_same_c3 : forall (m : mem) A v w cs, rw_cells usegs m A (C8 v :: cs) -> rw_cells usegs m A [C8 w] ->
  v = w.
Proof using.
  intros m A v w cs H1 H2. apply rw_cells_hd_c3 in H1.
  destruct H1 as [[_ B1] _]. destruct H2 as [[_ B2] _]. cbn [cells_bytes cbytes] in B1, B2.
  rewrite app_nil_r in B1, B2. destruct B1 as (_ & _ & B1). destruct B2 as (_ & _ & B2).
  assert (E : le8 v = le8 w).
  { apply list_ext_c3; [rewrite !length_le8; reflexivity|]. intros i Hi.
    rewrite <- B1 by exact Hi. rewrite <- B2 by (rewrite length_le8 in *; exact Hi). reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.

Lemma swrap32_small_c3 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof using.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma swrap32_mod_c3 : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> bv_swrap 32 a = bv_swrap 32 b.
Proof using.
  intros a b E. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite (Zplus_mod a), (Zplus_mod b), E. reflexivity.
Qed.

(** [addw]'s result for [avail_in + len] (below [2 * size], so below [2^32]) as a 64-bit word [Y]: [Y] is the
    sum below [2^31], the sum's 32 bits sign-extended above. *)
Lemma swrap_word_c3 : forall X sz, 0 <= X < 2 ^ 32 -> 0 <= sz < 2 ^ 31 -> X < 2 * sz ->
  exists Y, Z_to_bv 64 (bv_swrap 32 X) = Z_to_bv 64 Y /\ 0 <= Y < 2 ^ 64 /\ (X < sz -> Y = X)
            /\ (Y < sz <-> X < sz) /\ (sz <= X -> bv_swrap 32 (Y - sz) = X - sz).
Proof using.
  intros X sz HX Hs HXs.
  assert (Hlow : sz <= X -> bv_swrap 32 (X - sz) = X - sz) by (intros; apply swrap32_small_c3; lia).
  destruct (Z_lt_le_dec X (2 ^ 31)) as [Hl|Hh].
  - exists X. rewrite swrap32_small_c3 by lia. split; [reflexivity|]. split; [lia|]. split; [tauto|].
    split; [tauto|]. exact Hlow.
  - exists (X + (2 ^ 64 - 2 ^ 32)). split; [|split; [lia|split; [lia|split; [split; intros; lia|]]]].
    + apply Z_to_bv_eqm.
      assert (Ew : bv_swrap 32 X = X - 2 ^ 32).
      { unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
        replace (X + 2 ^ 31) with ((X + 2 ^ 31 - 2 ^ 32) + 1 * 2 ^ 32) by lia. rewrite Z_mod_plus_full.
        rewrite Z.mod_small by lia. lia. }
      rewrite Ew. replace (X + (2 ^ 64 - 2 ^ 32)) with ((X - 2 ^ 32) + 1 * 2 ^ 64) by lia.
      rewrite Z_mod_plus_full. reflexivity.
    + intros H. rewrite <- (Hlow H). apply swrap32_mod_c3.
      replace (X + (2 ^ 64 - 2 ^ 32) - sz) with ((X - sz) + (2 ^ 32 - 1) * 2 ^ 32) by lia. apply Z_mod_plus_full.
Qed.

Lemma gz_ok_ain_c3 : forall (g : G) a, gz_ok g -> 0 <= a < 2 ^ 32 -> gz_ok (set_ain a g).
Proof using. intros g a H Ha. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

Lemma gz_ok_pos_c3 : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof using. intros g p H Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

Lemma gz_ok_src_c3 : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof using. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** [wr_c3] for a handle whose pending input starts at [in] itself and fits in [size], when the fields
    [wr_api] reads otherwise are a handle's with [wr_c3] and buffers. *)
Lemma wr_c3_in0_c3 : forall (g g' : G), wr_c3 g -> g_size g <> 0 ->
  g_mode g' = g_mode g -> g_size g' = g_size g -> g_want g' = g_want g -> g_direct g' = g_direct g ->
  b_ptr (g_out g') = b_ptr (g_out g) ->
  s_z (g_strm g') = s_z (g_strm g) -> g_err g' = g_err g -> g_msg g' = g_msg g -> x_next (g_x g') = x_next (g_x g) ->
  s_nout (g_strm g') = s_nout (g_strm g) -> s_aout (g_strm g') = s_aout (g_strm g) ->
  s_src (g_strm g') = SrcIn 0 -> 0 <= s_ain (g_strm g') <= g_size g' -> wr_c3 g'.
Proof.
  intros g g' (Hs & Hw & Hf) Hsz Em Esz Ewt Ed Eo Ez Ee Emsg Ex En Ea Esrc Hain.
  assert (Eoff : in_off g' = 0) by (unfold in_off; rewrite Esrc; reflexivity).
  split; [intros _; exists 0; exact Esrc|]. split; [| intros _ _; exact Eoff].
  intros Hm'. rewrite Em in Hm'. destruct (Hw Hm') as (Hfr & Hroom & Hsrc & Hmsg & Hout & _ & Hszw).
  split; [split; [intros E; exfalso; apply Hsz; rewrite <- Esz; exact E | rewrite Ed, Eo, Ez; exact (proj2 Hfr)]|].
  split; [intros _ _; rewrite Eoff; lia|].
  split; [exists 0; exact Esrc|].
  split; [unfold msg_ok; rewrite Ee, Emsg; exact Hmsg|].
  split; [unfold out_ok, comp_live; rewrite Ex, En, Ea, Esz, Em, Ed; exact Hout|].
  split; [intros _; exact Eoff|].
  rewrite Esz, Ewt. exact Hszw.
Qed.

(** [wr_c3] back from an internal write call ([w_back], [res_w]'s invariants), with the flat clause. *)
Lemma wr_c3_back_c3 : forall (g g' : G), w_back g g' -> wr_c3 g -> room_ok g -> fresh_ok g' -> msg_ok g' ->
  out_ok g' -> flat_in g' -> wr_c3 g'.
Proof.
  intros g g' (Em & _ & Hsr & Hsi & Hsw) (Hs & Hw & _) Hr Hfr Hmsg Hout Hfl. destruct (Hsr Hs Hr) as [Hs' Hr'].
  split; [exact Hs'|]. split; [| exact Hfl].
  intros Hm. assert (Hm0 : g_mode g = GZ_WRITE) by (rewrite <- Em; exact Hm).
  destruct (Hw Hm0) as (_ & _ & Hsrc0 & _ & _ & _ & Hsz0).
  split; [exact Hfr|]. split; [exact Hr'|]. split; [exact (Hsi Hsrc0)|].
  split; [exact Hmsg | split; [exact Hout| split; [exact (Hfl Hm) | exact (Hsw Hsz0)]]].
Qed.

(** The z_stream's [next_in] (at [file + 136]) is [in + next_in - in]: C sets it to [in] when nothing is
    pending, which [GzRel.gz_fields] does not record then. *)
Definition ni_at (file : Z) (g : G) (ms : machine_state) : Prop :=
  rw_cells usegs (ms_mem ms) (file + 136) [C8 (Z_to_bv 64 (in_addr g + in_off g))].

(** A va_list at or above [sp], in memory unchanged at and above [sp], is still there, and above a lower sp. *)
Lemma vargs_agree_c3 : forall (m m' : mem) sp sp' VA slots args,
  vargs usegs m sp VA slots args -> (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> sp' <= sp ->
  vargs usegs m' sp' VA slots args.
Proof using.
  intros m m' sp sp' VA slots args (BY & HVA & HA) Hab Hsp. split; [|split; [lia|]].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hab. lia.
  - clear BY. revert slots HA. induction args as [|a args IH]; intros slots HA; [exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [H1 H2]. split; [|apply IH; exact H2].
    destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
    destruct H1 as (slack & BS & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
    eapply bytes_at_agree; [exact BS|]. intros x Hx. apply Hab. lia.
Qed.

Lemma zx32_wz_c3 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof using.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** [in]'s bytes replaced by as many: the handle owns the same, its fields keep their ranges. *)
Lemma owned_set_inb_c3 : forall (g : G) l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_inb l g)) = owned dblocks iblocks (Some g).
Proof using. intros g l E. unfold owned, gz_allocs, gz_owned, buf_allocs, set_inb, set_in. cbn. rewrite E. reflexivity. Qed.

Lemma gz_ok_set_inb_c3 : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof using. intros g l H E. unfold gz_ok in *. unfold set_inb, set_in. cbn. rewrite E. exact H. Qed.

(** What a callee keeps: cells and byte arrays inside one kept interval. *)
Lemma rw_cells_keeps_c3 : forall K (m m' : mem) A cs lo hi, keeps usegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (cells_size cs) <= hi -> rw_cells usegs m A cs -> rw_cells usegs m' A cs.
Proof using. intros K m m' A cs lo hi HK Hin H1 H2 H. eapply rw_cells_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma u8arr_keeps_c3 : forall K (m m' : mem) A bs lo hi, keeps usegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (length bs) <= hi -> u8arr usegs m A bs -> u8arr usegs m' A bs.
Proof using. intros K m m' A bs lo hi HK Hin H1 H2 H. eapply u8arr_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma owned_ain_src_inb_c3 : forall (g : G) a v l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_ain a (set_src v (set_inb l g)))) = owned dblocks iblocks (Some g).
Proof using. intros g a v l E. rewrite <- (owned_set_inb_c3 g l E). reflexivity. Qed.

(** [in]'s range, from the handle's: positive, its [2 * size] bytes below 2^63 (UBSan's pointer checks on it). *)
Lemma in_rng_u : forall (g : G) pin, g_size g <> 0 -> b_ptr (g_in g) = Some pin ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  0 < addr pin /\ addr pin + zlen (b_data (g_in g)) < 2 ^ 63.
Proof using.
  intros g pin Hsz Epin H. unfold gz_fp, gz_allocs, fp_of in H.
  rewrite (owned_split_c3 dblocks iblocks g pin Hsz Epin) in H. cbn [map] in H.
  apply Forall_inv_tail, Forall_inv in H. cbn [fst snd] in H. exact H.
Qed.


(** From 0x1ea78 (gz_vacate returned false in a0; the text's length in s1): the error / retry tests, the return. *)
Lemma vp_t_after : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g5 len
                          st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo -> g_mode gE = GZ_WRITE -> 0 <= len <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1eaa4
        (fun r8 r9 _ _ a0 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 len /\ a0 = Z_to_bv 64 0) g5 st ms ->
  implM usegs (if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
               else gret gops (Some g5, len))
        st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof using Hlaws client gret_mret.
  intros until ms. intros Hag Henv Hlo Hlo0 HmE Hlen H. unfold SN_TEXT_MAX in Hlen.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & (Er8 & Er9 & Ea0) & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  subst r8 r9 a0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g5 eq_refl) as [Hgok _].
  pose proof (Hag g5 Hgok) as Hag5. unfold in_int in Hag5.
  gz_ok_parts Hgok.
  destruct Hrel as (nxt5 & inp5 & outp5 & start5 & skip5 & ni5 & no5 & ti5 & to5 & how5 & eof5 & past5 & rst5 & ao5
                    & pad05 & pad15 & p15 & p25 & Hhead5 & _).
  apply head_again_c4 in Hhead5.
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | brf Kv].
  zstep. rewrite sx32_wz by lia. zstep. brf Ke.
  - assert (Hew : g_err g5 = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in Ke. rewrite Z.land_ones in Ke by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ Ke); lia. }
    zstep. zstep. ileave.
    rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
  - assert (Hne : g_err g5 <> Z_OK) by (unfold Z_OK; intros E; apply Ke; rewrite E; reflexivity).
    zstep. rewrite sx32_wz by lia. zstep. brf Kg.
    + ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with true.
      2:{ symmetry. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. exact Hne.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in Kg. rewrite Z.land_ones in Kg by lia.
            apply (mod64_int_eq_l _ _ Kg); lia. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
      split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
    + zstep. zstep. ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with false.
      2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply Kg. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
      split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
Qed.

Lemma vp_j4 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g3 len
                     st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  0 <= len <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1ea28
        (fun r8 r9 _ _ a0 _ _ _ _ => r8 = Z_to_bv 64 file /\ a0 = Z_to_bv 64 len
                                   /\ r9 = Z_to_bv 64 (in_addr g3 + (in_off g3 + s_ain (g_strm g3))))
        g3 st ms ->
  g_size g3 <> 0 -> g_mode g3 = GZ_WRITE -> gz_used g3 <= gz_used gE -> x_pos (g_x g3) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g3) = SrcIn 0 -> g_size g3 <= 32256 -> ni_at file g3 ms ->
  (len < g_size g3 -> lget (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) = 0) ->
  wr_ok s (g_fd gE) ->
  implM usegs (vp_tail14 g3 len) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof using Hvac Hstk_vac Hvac_nn vac_stk Hstk_nn Hwr_frame Hzri_keeps Hzrd_keeps Hzri_frame Hzrd_frame Hlaws client gbind_mbind gret_mret.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hlast Hwok.
  assert (Hoff : in_off g3 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & u3 & u4 & u5 & u6 &
                  F1 & fc1 & m1 & jk & -> & (Er8 & Eb0 & Er9) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b0 r9.
  assert (HmE : g_mode gE = GZ_WRITE) by (destruct Hvr1 as (E & _); rewrite <- E; exact Hmd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _).
  destruct (Hwa Hmd) as (Hfrs3 & Hroomw0 & _ & Hmsg3 & Hout3 & _).
  assert (Hroomw : in_off g3 + s_ain (g_strm g3) <= g_size g3).
  { destruct (Z.eq_dec (s_ain (g_strm g3)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g3)) = 2 * g_size g3) by (rewrite (Hinlen Hsz), Hmd; reflexivity).
  assert (Eia : in_addr g3 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  rewrite Eia.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. pose proof (keep_intro _ Hzs1) as KZs1. pose proof (keep_intro _ Hhead1) as KHead1.
  clear Hfields1 Hmem1 Hz1.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* next_in is [in] *)
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. rewrite Eia, Hoff, Z.add_0_r in Hni.
  pose proof (rw_cells_C8_same_c3 m1 (file + 136) _ _ _ Hzs1 Hni) as Eni. rewrite Eni in Hzs1. clear Hni.
  rewrite Hoff in Hroomw.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * g_size g3 <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g3 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  destruct (in_rng_u g3 pin Hsz Epin Hrng1) as (Hip0 & Hip1). rewrite <- Einp, Hdl in Hip1. rewrite <- Einp in Hip0.
  unfold vp_tail14. cbv zeta.
  unfold implM. apply impl_from_evt.
  (* vsnprintf's result: 0 returns 0 *)
  unfold SN_TEXT_MAX in Hlen, Hps.
  zstep. brf K0.
  { assert (E0 : len = 0) by (first [lia | kclean K0; lia]). subst len.
    zstep. zstep.
    ileave. cbn [orb Z.eqb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (E0 : len <> 0) by (first [lia | kclean K0; lia]). clear K0.
  (* size; a truncated text returns 0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K1.
  { (* size <= len: 0 *)
    zstep. zstep.
    ileave. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
    replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (len >=? g_size g3) with true by (symmetry; apply Z.geb_le; first [lia | kclean K1; lia]).
    cbn [orb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (K1' : len < g_size g3) by (first [lia | kclean K1; lia]). clear K1. rename K1' into K1.
  (* len < size: next[size - 1], the NUL either way *)
  pose proof Kmem1 as Hm. unfold keep in Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
  rewrite (split3_c3 (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) 1) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin.
  apply u8arr_app_c3 in Hin. destruct Hin as [_ Hin].
  apply u8arr_app_c3 in Hin. destruct Hin as [HB _].
  rewrite lsub1_c3 in HB by lia. rewrite (Hlast K1) in HB.
  rewrite gz_bytes_length_c3, length_firstn in HB.
  replace (inp1 + Z.of_nat (Init.Nat.min (Z.to_nat (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
                                         (length (b_data (g_in g3)))))
    with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) in HB by (unfold zlen in Hdl; lia).
  cbn [gz_bytes map] in HB. apply rw_C1_of_u8arr_c3 in HB.
  (* next + size - 1, checked for wrap *)
  zstep. zstep. zstep. zstep. zstep. ubrx KW.
  zstep.
  lazymatch goal with |- context [Z_to_bv 64 (?e + Z.land (g_size g3 + -1) 4294967295)] =>
    replace (e + Z.land (g_size g3 + -1) 4294967295) with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; lia)
  end.
  remember (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) as Ab2 eqn:EAb2.
  zstep. zstep. first [if_lit | br Kz].
  (* lw a1,144(s0); ld a2,16(s0); add; add; slt; mv s1,a0; slti *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1. pose proof (keep_intro _ Hf1) as KHf1.
  clear FR1 Hab1 Hf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(file, file + 184)] mm) as MUh; pose proof (wmono_refl usegs mm) as WMh end.
  (* sw; bne to the trap; sd *)
  zstep. zstep. ubrx KP. zstep.
  set (g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)).
  unfold keep in Kfields1, Kmem1, Kz1, KFR1, KHab1.
  pose proof Kmem1 as Hm0. destruct Hm0 as (Hin0 & _). specialize (Hin0 Hsz).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hin4 : u8arr usegs mm inp1 (gz_bytes (b_data (g_in g3))))
  end.
  { eapply u8arr_transport; [exact Hin0 | exact MUh | exact WMh |]. rewrite gz_bytes_length_c3. cbn.
    split; [| exact I]. unfold zlen in Hdl. lia. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hrel4 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g3)) g4)
  end.
  { eapply (gz_rel_hzin_c3 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
              m1 _ g3 g4 nxt1 inp1 outp1 start1 skip1 ni1 inp1 no1 ti1 to1 how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21
              nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - rewrite <- Hfile1. eapply munch_weaken; [| exact MUh]. intros x Hx. cbn in Hx |- *.
      unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. split; [lia | exact I].
    - exact WMh.
    - rewrite <- Hfile1. unfold gz_head. exact Hhead1.
    - rewrite <- Hfile1. unfold zs_head, GZ_OFF_STRM. exact Hzs1.
    - destruct Kfields1 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
      refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))).
      + intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. lia.
      +
        intros _. split.
        * intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. left.
          split; [lia|]. split; [lia|]. unfold zlen. lia.
        * intros E. exfalso. exact (Hsz E).
    - exact Hin4.
    - intros _. exists 0. split; [exact Hs0|]. change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len).
      change (b_data (g_in g4)) with (b_data (g_in g3)). lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf4 : gzf' st mm file (Some g4))
  end.
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel4] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_pos_c3; [apply gz_ok_ain_c3; [exact Hgok1 | lia] | cbn; lia] | split; [exact Hnz1 | exact Hhi1]]. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g3)) sp tp lo [(file, file + 184)] jk
                ra s0 s1 s2 s3 Henv1 Hfr1 KFR1 KHab1 Esp MUh) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
      rewrite <- Hfile1 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
    | exact WMh | assumption | ]
  end.
  (* mv a0,s0; jal gz_vacate *)
  zstep. zstep. ileave.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
  replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (len >=? g_size g3) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  rewrite (Hlast K1).
  cbn [orb negb Z.eqb].
  rewrite gbind_mbind.
  eapply implM_bind.
  { pose proof (Hvac g4 file) as HV. unfold call_contract, GZ_VACATE_PC_U in HV.
    eapply HV.
    - exact Hmd.
    - exact Hsz.
    - cbn. pose proof Hgok1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA3 & _). clear - HA3 E0 Hlen Hps. lia.
    - cbn. lia.
    - split; [intros E; exfalso; exact (Hsz E) | exact (proj2 Hfrs3)].
    - exact Hmsg3.
    - exact Hout3.
    - intros _. exists 0. exact Hs0.
    - exact Henv2.
    - split; [exact Hf4|]. split; [reflexivity|].
      destruct Hvr1 as (_ & Efd & _). change (g_fd g4) with (g_fd g3). rewrite Efd.
      exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok).
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros [g5 vr5] st5 ms5 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 & Ems &
                     Hfc5 & Henv5 & Hfr5 & Hkp5 & HR5).
  subst ms5.
  destruct HR5 as (Ea0 & Evr & Hf5 & Hfrs5 & Hmsg5 & Hout5 & Hwb5 & Hus5 & Hsz5 & Hxp5 & Hdir5 & Hg5).
  cbn [fst snd] in *. subst e0 vr5.
  replace (ret_pc (Z_to_bv 64 125604)) with (Z_to_bv 64 125604) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st5 m _ m5 sp jk ra s0 s1 s2 s3 Hfr2 Hfr5 FR2 Hab2 Esp) as (Hfr6 & FR6 & Hab6).
  assert (Hwi5 : wr_c3 g5).
  { destruct Hg5 as [(-> & Hrm4) | (A0 & Es5)].
    - apply (wr_c3_in0_c3 g3 g4 Hwi1 Hsz); try reflexivity.
      + exact Hs0.
      + unfold in_off in Hrm4. change (s_src (g_strm g4)) with (s_src (g_strm g3)) in Hrm4. rewrite Hs0 in Hrm4.
        change (g_size g4) with (g_size g3) in Hrm4 |- *.
        change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len) in Hrm4 |- *.
        pose proof Hgok1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA3 & _).
        clear - Hrm4 Hlen HA3. lia.
    - split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
      intros Hm5. split; [exact Hfrs5|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
      split; [exists 0; exact Es5|].
      split; [exact Hmsg5 | split; [exact Hout5| split; [intros Ha; exfalso; exact (Ha A0)|]]].
      pose proof Hwb5 as (Em5' & _ & _ & _ & Hsw5). refine (Hsw5 _).
      assert (Hm3 : g_mode g3 = GZ_WRITE) by (change (g_mode g3) with (g_mode g4); rewrite <- Em5'; exact Hm5).
      exact (szw_of_c3 g3 Hwi1 Hm3). }
  assert (Hvr5 : vp_rel gE g5).
  { destruct Hwb5 as (Em5 & Efd5 & _). destruct Hvr1 as (V1 & V2 & V3 & V4).
    split; [rewrite Em5; exact V1|]. split; [rewrite Efd5; exact V2|].
    split; [rewrite Hus5; unfold g4, gz_used in *; cbn; unfold SN_TEXT_MAX; lia|].
    rewrite Hxp5. unfold g4. cbn. lia. }
  cbv beta iota.
  apply (vp_t_after ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE O0 g5 len st5 _ Hag Henv Hlo48 Hlo0 HmE Hlen).
  unfold vp_at. do 24 eexists. split; [reflexivity|].
  split; [repeat split|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
  split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
Qed.

Lemma vp_j3 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE Fm VA slots fmt args out
                     (O0 : list (ptr * Z)) g2 st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  fmt_in usegs m Fm VA fmt -> vargs usegs m (bv_unsigned sp) VA slots args ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e9a4
        (fun r8 r9 _ _ a0 _ a2 _ a4 => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 (s_ain (g_strm g2))
                                     /\ a0 = Z_to_bv 64 (in_addr g2) /\ a2 = Z_to_bv 64 Fm /\ a4 = Z_to_bv 64 VA)
        g2 st ms ->
  g_size g2 <> 0 -> g_mode g2 = GZ_WRITE -> gz_used g2 <= gz_used gE -> x_pos (g_x g2) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g2) = SrcIn 0 -> g_size g2 <= 32256 -> ni_at file g2 ms -> wr_ok s (g_fd gE) ->
  implM usegs (vp_body14 fmt args g2) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof using Hvac Hstk_vac Hvac_nn vac_stk Hmmv_nn Hstk_nn Hstk_mmv Hstk_vsn Hstk_comp Hmmv Hvsn Hcomp Hwr_frame Hzri_keeps Hzrd_keeps Hzri_frame Hzrd_frame Hlaws mmv_stk vsn_stk client gbind_mbind gret_mret.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hfmt Hva Hgv Hsh Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hwok.
  assert (Hoff : in_off g2 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & u3 & u4 & u5 & u6 &
                  F1 & fc1 & m1 & jk & -> & (Er8 & Er9 & Eb0 & Eb2 & Eb4) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1
                  & Hvr1 & Hab1).
  subst r8 r9 b0 b2 b4.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g2 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hmem1 as Hmm1. destruct Hmm1 as (Hin1 & _). specialize (Hin1 Hsz).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _). destruct (Hwa Hmd) as (_ & Hroomw0 & _).
  assert (Hroomw : in_off g2 + s_ain (g_strm g2) <= g_size g2).
  { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g2)) = 2 * g_size g2) by (rewrite (Hinlen Hsz), Hmd; reflexivity).
  assert (Eia : in_addr g2 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. pose proof (keep_intro _ Hni) as KHni.
  destruct (in_rng_u g2 pin Hsz Epin Hrng1) as (Hip0 & Hip1). rewrite <- Einp, Hdl in Hip1. rewrite <- Einp in Hip0.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1.
  pose proof Hva as Hva0. destruct Hva0 as (_ & HVA & _).
  pose proof (keep_intro _ Hva) as Kva. pose proof (keep_intro _ Hzs1) as KZs1. pose proof (keep_intro _ Hhead1) as KHead1.
  pose proof (keep_intro _ Hfmt) as Kfmt.
  clear Hfields1 Hmem1 Hz1 FR1 Hab1 Hva Hfmt.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* next_in is [in]: the z_stream's first word, for the load *)
  pose proof (rw_cells_C8_same_c3 m1 (file + 136) _ _ _ Hzs1 Hni) as Eni. rewrite Eni in Hzs1. clear Hni.
  rewrite Eia, Hoff, Z.add_0_r in Hzs1.
  (* the byte next[size - 1] of [in] apart *)
  set (data := b_data (g_in g2)) in *. set (sz := g_size g2) in *. set (nx := in_off g2 + s_ain (g_strm g2)) in *.
  assert (Hk : 0 <= nx + sz - 1 < zlen data) by (unfold nx in *; lia).
  (* [in] in four: before next, next's window but its last byte, that byte, after the window *)
  rewrite (split4_c3 data nx sz) in Hin1 by (unfold nx in *; lia).
  rewrite !gz_bytes_app_c3 in Hin1.
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinA Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinW Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinB HinC].
  rewrite !gz_bytes_length_c3 in HinW, HinB, HinC.
  assert (L1 : Z.of_nat (length (firstn (Z.to_nat nx) data)) = nx) by (rewrite length_firstn; unfold zlen in *; lia).
  assert (L2 : Z.of_nat (length (lsub data nx (sz - 1))) = sz - 1).
  { pose proof (zlen_lsub_c3 data nx (sz - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Z2. unfold zlen in Z2. exact Z2. }
  assert (L3 : length (lsub data (nx + sz - 1) 1) = 1%nat).
  { pose proof (zlen_lsub_c3 data (nx + sz - 1) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Z3. unfold zlen in Z3. lia. }
  repeat rewrite gz_bytes_length_c3 in HinW. repeat rewrite gz_bytes_length_c3 in HinB. repeat rewrite gz_bytes_length_c3 in HinC.
  rewrite L1 in HinW, HinB, HinC. rewrite L2 in HinB, HinC. rewrite L3 in HinC. change (Z.of_nat 1) with 1 in HinC.
  replace (inp1 + nx + (sz - 1)) with (inp1 + (nx + sz - 1)) in HinB by lia.
  replace (inp1 + nx + (sz - 1) + 1) with (inp1 + (nx + sz)) in HinC by lia.
  apply rw_cells_of_u8arr in HinB. rewrite gz_bytes_length_c3, L3 in HinB.
  pose proof (keep_intro _ HinA) as KHinA. pose proof (keep_intro _ HinW) as KHinW. pose proof (keep_intro _ HinC) as KHinC.
  clear HinA HinW HinC.
  unfold implM. apply impl_from_evt.
  (* in, next_in; UBSan's checks on next_in - in and next_in + avail_in *)
  rewrite Eia.
  zstep. zstep. zstep. zstep. ubrx KN1.
  zstep. zstep. zstep. zstep. zstep. zstep. ubrx KN2.
  zstep. zstep. ubrx KN3.
  zstep. zstep. zstep. zstep. ubrx KN4.
  (* size; next = in + nx; next + size - 1, checked *)
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. ubrx KN5.
  zstep. zstep. zstep. ubrx KN6.
  zstep. ubrx KN7.
  (* next = in + nx; next + size - 1 *)
  replace (inp1 + (inp1 - inp1) + s_ain (g_strm g2) + Z.land (sz + -1) 4294967295) with (inp1 + (nx + sz - 1)).
  2:{ change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. unfold nx. lia. }
  replace (inp1 + (inp1 - inp1) + s_ain (g_strm g2)) with (inp1 + nx) by (unfold nx; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(inp1 + (nx + sz - 1), inp1 + (nx + sz - 1) + 1)] mm) as MUb;
    pose proof (wmono_refl usegs mm) as WMb end.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * sz <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Hdl in D1. lia. }
  (* the byte's address as a variable, for the store tactics' address matching, with its value for their
     prover *)
  remember (inp1 + (nx + sz - 1)) as Ab eqn:EAb.
  zstep.
  (* the rest of [in] across the byte's store *)
  unfold keep in KHinA, KHinW, KHinC.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (HinA : u8arr usegs mm inp1 (gz_bytes (firstn (Z.to_nat nx) data)));
    [ eapply u8arr_transport; [exact KHinA | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L1; cbn; split; [lia | exact I] | ];
    assert (HinW : u8arr usegs mm (inp1 + nx) (gz_bytes (lsub data nx (sz - 1))));
    [ eapply u8arr_transport; [exact KHinW | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L2; cbn; split; [lia | exact I] | ];
    assert (HinC : u8arr usegs mm (inp1 + (nx + sz)) (gz_bytes (skipn (Z.to_nat (nx + sz)) data)));
    [ eapply u8arr_transport; [exact KHinC | exact MUb | exact WMb |];
      cbn; split; [lia | exact I] | ]
  end.
  clear KHinA KHinW KHinC.
  (* vsnprintf(next, size, format, va) *)
  zstep. rewrite zx32_wz_c3 by lia. zstep. zstep. zstep.
  (* the world after the byte's store, still the gz layer's own write *)
  assert (Hin_own : In (inp1, inp1 + zlen data) (fp_of addr (owned dblocks iblocks (Some g2)))).
  { cbn [owned gz_allocs fp_of map]. right. fold (fp_of addr (gz_owned dblocks iblocks g2)).
    rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). cbn [fp_of map fst snd]. left. rewrite <- Einp. reflexivity. }
  unfold keep in KFR1, KHab1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g2)) sp tp lo [(Ab, Ab + 1)] jk
                ra s0 s1 s2 s3 Henv1 Hfr1 KFR1 KHab1 Esp MUb) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn; split; [| exact I]; pose proof (outside_mem _ _ _ x Hin_own Hx); lia
    | exact WMb | assumption | ]
  end.
  (* the window vsnprintf fills: its first size - 1 bytes and the NUL just stored *)
  set (bsW := lsub data nx (sz - 1) ++ [0]).
  lazymatch goal with HB : rw_cells _ ?mm Ab [C1 (Z_to_bv 8 0)] |- _ =>
    assert (HD : u8arr usegs mm (inp1 + nx) (gz_bytes bsW));
    [ unfold bsW; rewrite gz_bytes_app_c3; apply (proj2 (u8arr_app_c3 usegs _ _ _ _)); split; [exact HinW|];
      rewrite gz_bytes_length_c3, L2; replace (inp1 + nx + (sz - 1)) with Ab by lia; exact (u8arr_of_C1_c3 _ _ _ HB)
    | clear HB HinW ] end.
  assert (LW : zlen bsW = sz) by (unfold bsW; rewrite zlen_app_c3; unfold zlen at 2; cbn [length]; unfold zlen in *; lia).
  set (Kx := (file, file + 248) :: fp_of addr (rest_allocs dblocks iblocks g2)
             ++ [(inp1, inp1 + nx); (inp1 + nx + sz, inp1 + 2 * sz)]).
  assert (Hnx : 0 <= nx) by (unfold nx; lia).
  (* what vsnprintf keeps misses the window: the state block, the allocations after [in], [in] around the
     window *)
  assert (DJ : disj_all [(inp1 + nx, inp1 + nx + sz)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn; split; [lia | exact I] |].
    apply Forall_app. split.
    - apply Forall_forall. intros iv Hiv.
      pose proof (rest_sep_c3 addr dblocks iblocks g2 pin iv Hsz Epin Hdisj1 Hiv) as D.
      rewrite <- Einp in D. change (b_data (g_in g2)) with data in D. rewrite Hdl in D.
      cbn [disjoint_from] in D |- *. split; [lia | exact I].
    - apply Forall_cons; [cbn; split; [lia | exact I] |]. apply Forall_cons; [cbn; split; [lia | exact I] |].
      apply Forall_nil. }
  ileave.
  eapply implM_evt.
  { eapply implM_mret_evt_c3. rewrite <- gret_mret.
    pose proof (Hvsn (owned dblocks iblocks (Some g2)) (inp1 + nx) sz Fm VA bsW fmt slots args out Kx) as HV.
    unfold call_contract in HV.
    eapply HV.
    - lia.
    - exact LW.
    - exact Hgv.
    - exact Hsh.
    - exact Hlen.
    - exists pin, (zlen data). split.
      + cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). left. reflexivity.
      + rewrite <- Einp. lia.
    - exact DJ.
    - (* what vsnprintf keeps lies in the owned blocks: the state block, the other allocations, [in] *)
      unfold Kx. apply Forall_cons.
      + exists (g_self g2), GZ_STATE_SIZE. split; [cbn [owned gz_allocs]; left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile1. unfold GZ_STATE_SIZE. lia.
      + apply Forall_app. split.
        * apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin).
          exists p, k. split; [| cbn [fst snd]; lia].
          cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). right. exact Hin.
        * apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
            exists pin, (zlen data);
            (split; [cbn [owned gz_allocs]; right; rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin); left;
                     reflexivity|]);
            cbn [fst snd]; rewrite <- Einp; lia.
    - exact Henv2.
    - split; [exact HD|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold keep in Kfmt; eapply fmt_in_agree_c3; [exact Kfmt | lia | intros x Hx; apply Hab2; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      unfold keep in Kva. eapply vargs_agree_c3; [exact Kva | exact Hab2 | rewrite Esp; lia].
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros ms' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & Hc0 & HY).
  subst ms'. rewrite gzw_wz in Hc0. subst e0.
  replace (ret_pc (Z_to_bv 64 125480)) with (Z_to_bv 64 125480) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st m _ m3 sp jk ra s0 s1 s2 s3 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
  (* from the entry of 0x1e1dc on, only the window changed *)
  assert (KK : keeps usegs Kx m1 m3).
  { eapply keeps_trans; [| exact Hkp3].
    eapply disj_all_keeps; [exact MUb | exact WMb |]. eapply disj_all_shrink; [exact DJ | lia | lia]. }
  (* the model's [in] after vsnprintf *)
  set (X := firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]) in *.
  assert (Hout0 : 0 <= zlen out) by (unfold zlen; lia).
  assert (LX : zlen X = Z.min (zlen out) (sz - 1) + 1).
  { unfold X. rewrite zlen_app_c3, zlen_firstn_c3 by (unfold zlen in *; lia). reflexivity. }
  replace (vp_body14 fmt args g2) with (vp_tail14 (set_inb (lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X) g2) (zlen out))
    by (symmetry; apply vp_body_tail14; exact Hgv).
  set (inb2 := lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X).
  assert (Einb : inb2 = firstn (Z.to_nat nx) data ++ lput bsW 0 X ++ skipn (Z.to_nat (nx + sz)) data).
  { unfold inb2, bsW. apply inb2_split_c3; lia. }
  assert (Zinb : zlen inb2 = zlen data).
  { rewrite Einb, !zlen_app_c3, zlen_firstn_c3, zlen_skipn_c3, zlen_lput_c3 by (try rewrite LW; lia).
    rewrite LW. lia. }
  assert (HinAll : u8arr usegs m3 inp1 (gz_bytes inb2)).
  { rewrite Einb, !gz_bytes_app_c3.
    apply (proj2 (u8arr_app_c3 usegs _ _ _ _)). split.
    { eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; left; reflexivity | lia
                             | rewrite gz_bytes_length_c3, L1; lia | exact HinA]. }
    rewrite gz_bytes_length_c3, L1.
    apply (proj2 (u8arr_app_c3 usegs _ _ _ _)). split; [exact HY|].
    rewrite gz_bytes_length_c3.
    replace (inp1 + nx + Z.of_nat (length (lput bsW 0 X))) with (inp1 + (nx + sz)).
    2:{ pose proof (zlen_lput_c3 bsW X 0 ltac:(lia) ltac:(lia)) as Z1. unfold zlen in Z1, LW. lia. }
    eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; right; left; reflexivity | lia
                           | rewrite gz_bytes_length_c3, length_skipn; unfold zlen in Hdl, Hk; lia | exact HinC]. }
  (* the handle with that [in] *)
  unfold keep in Kfields1, Kmem1, Kz1, KHead1, KZs1.
  assert (Hrel3 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2))
                    (set_inb inb2 g2)).
  { eapply (gz_rel_hzin_keeps_c3 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
              m1 m3 g2 (set_inb inb2 g2) nxt1 inp1 outp1 start1 skip1 ni1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
              pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - eapply keeps_sub; [exact KK|]. apply not_outside_sub. unfold rest_ivs. apply Forall_cons.
      + exists (file, file + 248). split; [unfold Kx; left; reflexivity|]. cbn [fst snd]. rewrite <- Hfile1.
        unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia]. unfold Kx. right. apply in_or_app. left. exact Hiv.
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia
                                | rewrite gz_head_size; change (Z.of_nat 136) with 136; lia | exact KHead1].
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | unfold GZ_OFF_STRM; lia
                                | rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB; cbn; lia | exact KZs1].
    -
      exact (fields_set_inb_c3 g2 inb2 _ _ _ _ _ _ _ _ _ _ _ _ Kfields1 Zinb).
    - exact HinAll.
    - intros Ha. destruct (Hsrcw Ha) as [off Eo]. exists off. split; [exact Eo|].
      assert (Eio : in_off g2 = off) by (unfold in_off; rewrite Eo; reflexivity).
      change (zlen (b_data (g_in (set_inb inb2 g2)))) with (zlen inb2). rewrite Zinb.
      change (s_ain (g_strm (set_inb inb2 g2))) with (s_ain (g_strm g2)).
      assert (Enx : nx = in_off g2 + s_ain (g_strm g2)) by reflexivity. lia.
    - reflexivity.
    - reflexivity.
    - exact Zinb.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Hf3 : gzf' st m3 file (Some (set_inb inb2 g2))).
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel3] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_set_inb_c3; [exact Hgok1 | exact Zinb] | split; [exact Hnz1 | exact Hhi1]]. }
  eapply (vp_j4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE O0 (set_inb inb2 g2) (zlen out) st
            _ Hag Henv Hlo Hlo0 Hsp).
  - unfold SN_TEXT_MAX in *. lia.
  - unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; [reflexivity | rewrite <- Eia; reflexivity]]|].
    split; [exact Hfc3|].
    split; [rewrite owned_set_inb_c3 by exact Zinb; exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi1|]. split; [exact Hvr1|].
    exact Hab4.
  - exact Hsz.
  - exact Hmd.
  - exact Hus.
  - exact Hps.
  - exact Hs0.
  - exact Hszb.
  - unfold ni_at. cbn [ms_mem MS]. unfold keep in KHni.
    eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia | cbn; lia | exact KHni].
  - (* the window's last byte: the text's NUL when it fills the window, else the NUL stored first *)
    intros Hl. change (zlen out < sz) in Hl. change (lget inb2 (nx + sz - 1) = 0).
    rewrite Einb. rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3; lia).
    rewrite zlen_firstn_c3 by lia. replace (nx + sz - 1 - nx) with (sz - 1) by lia.
    rewrite lget_app_l_c3 by (rewrite zlen_lput_c3 by lia; lia).
    apply win_last_c3; [exact LW | lia | | lia | ].
    + unfold bsW. pose proof (lget_last_c3 (lsub data nx (sz - 1)) 0) as E. unfold zlen in E. rewrite L2 in E. exact E.
    + intros EX. unfold X.
      transitivity (lget (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0])
                         (zlen (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out))).
      * f_equal. rewrite zlen_firstn_c3 by lia. lia.
      * apply lget_last_c3.
  - exact Hwok.
Qed.



(** A handle gzvprintf returns unchanged: the API's post with its own invariant. *)
Lemma vp_res_same : forall (f : option G) (file v : Z) (s' : St) (m' : mem) (a0' : word),
  api_ok f -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (f, v) s' m' a0' ->
  res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f SN_TEXT_MAX file (f, v) s' m' a0'.
Proof using.
  intros f file v s' m' a0' Ha Hv Hres.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; exact E|]. intros g g' E1 E2. rewrite E1 in E2. injection E2 as <-.
  split; [reflexivity|]. split; [reflexivity|]. unfold SN_TEXT_MAX. split; lia.
Qed.

Definition ni_pin14 (g : G) (inp ni : Z) : Prop :=
  g_mode g = GZ_WRITE -> g_size g <> 0 ->
  match s_src (g_strm g) with
  | SrcIn off => (ni = inp + off /\ 0 <= off <= zlen (b_data (g_in g))) \/ (ni = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
  | SrcUser _ _ => True
  end.

Lemma pin_in0_c3 : forall (g : G) inp, s_src (g_strm g) = SrcIn 0 -> s_ain (g_strm g) = 0 ->
  g_mode g = GZ_WRITE ->
  (g_size g <> 0 ->
     match s_src (g_strm g) with
     | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g)))
                    \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
     | SrcUser _ _ => True
     end)
  /\ (g_size g = 0 -> s_src (g_strm g) = SrcIn 0 /\ s_ain (g_strm g) = 0).
Proof using.
  intros g inp Es Ea _. split.
  - intros _. rewrite Es. left. split; [lia|]. split; [lia|]. unfold zlen. lia.
  - intros _. split; assumption.
Qed.

Lemma ni_pin_of_fields_c3 : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin14 g inp ni.
Proof using.
  intros g inp outp nxt start skip ni no how eof past rst ao (_ & _ & _ & _ & _ & _ & _ & _ & H9) Hm Hs.
  exact (proj1 (H9 Hm) Hs).
Qed.

Lemma wr_c3_of_api : forall g : G, api_ok (Some g) -> wr_c3 g.
Proof using.
  intros g Ha. destruct (Ha g eq_refl) as (Hs & Hw & _). split; [exact Hs|]. split; [exact Hw|].
  intros Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & Hfl & _). exact Hfl.
Qed.

(** The epilogue (0x1eac0, [mv a0, a3]): restore ra and s0..s3, return. *)
Lemma vp_epi0 : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c s m lo
    (O0 : list (ptr * Z)) (rr : A) (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop) s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  (exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 t3 t4 t5 t6 : word) (F' : bvmap 5 word)
          (fc' : bv 32) (m' : mem) (jk : list byte),
     ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                   r18 r19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 0x1eaec) fc' None m' (seg_rom usegs)
     /\ frm0 fc' /\ env c s' m' (O' rr) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m m' sp []
     /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\ R rr s' m' a3) ->
  evt usegs (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] O' R rr s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & -> & Hfc & Henv' & Hfr & FR & HR).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hpop : env c s' m' (O' rr) sp tp lo).
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 48) with 48 in Hs2. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  do 8 zstep.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Hpop|]. split; [exact Hfr|]. split; [apply keeps_nil| exact HR].
Qed.

(** The epilogue with the entry's handle unchanged (any mode). *)
Lemma vp_epi_same : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g (O0 : list (ptr * Z)) v
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  api_ok (Some g) -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1eaec
        (fun _ _ _ _ _ _ _ a3 _ => a3 = gzw v) g s' ms' ->
  evt usegs (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g, v) s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 Hapi Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & -> & Ha3 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  unfold vp_Q. eapply vp_epi0; [exact Henv | exact Hlo | exact Hlo0 |].
  do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. apply (vp_res_same (Some g) file v s' _ _ Hapi Hv). split; [exact Ha3 | exact Hf].
Qed.

Lemma vp_at_gzok : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms',
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms' -> gz_ok g'.
Proof using.
  intros until ms'. intros H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & _ & _ & _ & _ & _ & _ & Hf & _).
  exact (proj1 (proj2 Hf g' eq_refl)).
Qed.

Lemma gz_ok_inlen_w : forall g : G, gz_ok g -> g_size g <> 0 -> g_mode g = GZ_WRITE -> zlen (b_data (g_in g)) = 2 * g_size g.
Proof using.
  intros g H Hs Hm.
  pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hil & _).
  rewrite (Hil Hs), Hm. reflexivity.
Qed.

(** After the first vacate, the error / retry tests: a set error with no retry pending returns it (0x1eac0, a3 the
    error); otherwise on to 0x1e968 with a0 as it was ([R0]). *)
Definition vp_V1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g' : G) (R0 : word) (s' : St) (ms' : machine_state) : Prop :=
  if negb (g_err g' =? Z_OK) && (g_again g' =? 0)
  then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1eaec
         (fun _ _ _ _ _ _ _ a3 _ => a3 = gzw (g_err g')) g' s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e994
         (fun r8 _ _ _ a0 _ a2 _ a4 => r8 = Z_to_bv 64 file /\ a0 = R0 /\ a2 = Z_to_bv 64 Fm /\ a4 = Z_to_bv 64 VA)
         g' s' ms'.

Definition vp_JV (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g1 : G) (r : G * bool) (s' : St) (ms' : machine_state) : Prop :=
  snd r = false /\ g_size (fst r) = g_size g1 /\ g_mode (fst r) = g_mode g1 /\ gz_used (fst r) = gz_used g1
  /\ x_pos (g_x (fst r)) = x_pos (g_x g1)
  /\ (fst r = g1 \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
  /\ exists R0 : word, (s_ain (g_strm (fst r)) <> 0 -> R0 = Z_to_bv 64 (in_addr (fst r) + in_off (fst r)))
       /\ vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE (fst r) R0 s' ms'.

(** 0x1e938: a set error; s3 = 1, so no stall; [again] (lw a1,76(s0)) 0 returns the error. *)
Lemma vp_tBC : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R0 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) -> g_err g' <> Z_OK ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e964
        (fun r8 _ _ r19 a0 _ a2 a3 a4 => r8 = Z_to_bv 64 file /\ r19 = Z_to_bv 64 1 /\ a0 = R0
                                          /\ a2 = Z_to_bv 64 Fm /\ a3 = Z_to_bv 64 (g_err g') /\ a4 = Z_to_bv 64 VA)
        g' s' ms' ->
  evt usegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R0 s') ms'.
Proof using.
  intros until R0. intros Hag Herr H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & -> & (Er8 & Er19 & Ea0 & Ea2 & Ea3 & Ea4) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r19 a0 a2 a3 a4.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  pose proof (Hag g' Hgok) as Hag0. unfold in_int in Hag0.
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  apply head_again_c4 in Hhead.
  (* bnez s3; lw a1,76(s0); beqz a1 *)
  zstep. if_lit. zstep. rewrite sx32_wz by lia. zstep. brf K5.
  - apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with true.
    2:{ symmetry. apply andb_true_intro. split.
        - apply negb_true_iff. apply Z.eqb_neq. exact Herr.
        - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K5. rewrite Z.land_ones in K5 by lia.
          apply (mod64_int_eq_l _ _ K5); lia. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; f_equal; unfold in_int in *; symmetry; apply Z.mod_small; lia|].
    split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with false.
    2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply K5. rewrite E. reflexivity. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x1e928 (mv a4,s2; mv a2,s1; lw a3,120(s0); beqz a3): no error goes on to 0x1e968, an error to the retry
    test. *)
Lemma vp_t928 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R0 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e954
        (fun r8 r9 r18 r19 a0 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA
                                          /\ r19 = Z_to_bv 64 1 /\ a0 = R0)
        g' s' ms' ->
  evt usegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R0 s') ms'.
Proof using.
  intros until R0. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & -> & (Er8 & Er9 & Er18 & Er19 & Ea0) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 a0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. zstep. zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R0 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x1ea34 (mv a4,s2; mv a2,s1; lw a3,120(s0); bnez a3; j 0x1e968), after the vacate's gz_comp and next_in = in. *)
Lemma vp_tA34 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R0 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1ea60
        (fun r8 r9 r18 r19 a0 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA
                                          /\ r19 = Z_to_bv 64 1 /\ a0 = R0)
        g' s' ms' ->
  evt usegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R0 s') ms'.
Proof using.
  intros until R0. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & jk & -> & (Er8 & Er9 & Er18 & Er19 & Ea0) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 a0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. zstep. zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R0 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    zstep.
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** The first vacate, inlined (0x1e8b0 .. 0x1e928, and 0x1ea30 after gz_comp). *)
Lemma vp_vac : forall (g g1 : G) (file Fm VA : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl)
    (s : St) (m : mem) (lo : Z) (O0 : list (ptr * Z)) st3 ms3,
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  wr_ok s (g_fd g) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1e8dc
        (fun r8 r9 r18 _ _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA) g1 st3 ms3 ->
  g_size g1 <> 0 -> g_mode g1 = GZ_WRITE ->
  implM usegs (gz_vacate gops gfuel g1) st3 (vp_JV ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1)
        ms3.
Proof using Hstk_nn Hstk_comp Hcomp Hwr_frame Hzri_frame Hzrd_frame Hlaws client gbind_mbind gret_mret vac_stk Hvac_nn Hstk_vac.
  intros g g1 file Fm VA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo O0 st3 ms3
         Henv Hlo Hsp Hwok0 HJ2 Hsz1 Hmd1.
  pose proof again_of_ok_c3 as Hag.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. pose proof Hst as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_comp) as Hsn_c. pose proof (Hstk_nn FGzvprintf) as Hsn_v.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  destruct HJ2 as (ra3 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & v3 & v4
                   & v5 & v6 & F3 & fc3 & m3 & jk3 & -> & (Eq8 & Eq9 & Eq18) & Hfc3 & Henv3 & Hfr3 & FR3 & Hf3 & Hwi3 & Hvr3
                   & Hab3).
  subst q8 q9 q18.
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
  destruct (proj2 Hf3 g1 eq_refl) as [Hgok3 _].
  pose proof (gz_ok_inlen_w g1 Hgok3 Hsz1 Hmd1) as Hlen3.
  pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
  pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] _].
  destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                     & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
  pose proof (ni_pin_of_fields_c3 _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields3 Hmd1 Hsz1) as Hni.
  destruct (srcin_of_c3 g1 Hwi3 Hmd1) as (off & Eoff). rewrite Eoff in Hni.
  pose proof Hfields3 as (Hfi3 & _). destruct (Hfi3 Hsz1) as (pin & Epin & Einp).
  pose proof (in_rng_u g1 pin Hsz1 Epin Hrng3) as Hrin.
  assert (Eio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
  assert (Eia : in_addr g1 = addr pin) by (unfold in_addr; rewrite Epin; reflexivity).
  destruct (proj1 (proj2 Hwi3) Hmd1) as (Hfs3 & Hroom3 & _ & Hmsg3 & Hout3 & Hflat3 & Hszw3).
  assert (Ha31 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea|Ea]; [lia|].
    specialize (Hroom3 Hsz1 Ea). rewrite Eio in Hroom3. lia. }
  pose proof (keep_intro _ Hfields3) as Kfields3. pose proof (keep_intro _ Hmem3) as Kmem3.
  pose proof (keep_intro _ Hz3) as Kz3. clear Hfields3 Hmem3 Hz3.
  unfold gz_head in Hhead3. unfold zs_head, GZ_OFF_STRM in Hzs3.
  subst inp3.
  unfold implM. apply impl_from_evt.
  (* ld a0,136(s0); li s3,1; beqz a0 *)
  zstep. zstep. zstep. brf K0.
  - (* next_in NULL *)
    destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
    { exfalso. subst ni3. kclean K0. lia. }
    subst ni3 off.
    ileave. unfold gz_vacate.
    replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
      by (symmetry; apply Z.leb_le; rewrite Eio, Ea; lia).
    rewrite gret_mret. apply implM_ret.
    eapply evt_mono.
    { apply (vp_t928 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
               (Z_to_bv 64 0) Hag).
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
      split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
    intros ms' HV. unfold vp_JV. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [left; reflexivity|].
    exists (Z_to_bv 64 0). split; [intros C; exfalso; exact (C Ea) | exact HV].
  - destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
    2:{ exfalso. subst ni3. apply K0. reflexivity. }
    subst ni3.
    zstep. rewrite zx32_wz_c3 by lia.
    zstep. zstep. ubrx KN1.
    zstep. rewrite zx32_wz_c3 by lia.
    zstep. zstep. zstep. ubrx KN2.
    zstep. zstep. zstep. zstep. ubrx KN3.
    zstep. zstep. brf K1;
      rewrite ?unsigned_lit_wrap in K1;
      change 18446744073709551615 with (Z.ones 64) in K1; rewrite ?Z.land_ones in K1 by lia;
      repeat (rewrite Z.mod_small in K1 by lia).
    + (* the input ends inside the first half: nothing to do *)
      ileave. unfold gz_vacate.
      replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
        by (symmetry; apply Z.leb_le; rewrite Eio; lia).
      rewrite gret_mret. apply implM_ret.
      eapply evt_mono.
      { apply (vp_t928 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
                 (Z_to_bv 64 (addr pin + off)) Hag).
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
        split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
      intros ms' HV. unfold vp_JV. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [left; reflexivity|].
      exists (Z_to_bv 64 (addr pin + off)). split; [intros _; rewrite Eia, Eio; reflexivity | exact HV].
    + (* the input reaches into the second half: gz_comp(state, Z_NO_FLUSH) *)
      zstep. zstep. zstep. ileave. unfold gz_vacate.
      replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with false
        by (symmetry; apply Z.leb_gt; rewrite Eio; lia).
      rewrite gbind_mbind.
      eapply implM_bind.
      { pose proof (Hcomp g1 file Z_NO_FLUSH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
        eapply HC.
        - unfold Z_NO_FLUSH, Z_BLOCK. lia.
        - exact Hmd1.
        - exact Hfs3.
        - exact Hmsg3.
        - exact Hout3.
        - exact Ha31.
        - exact Henv3.
        - split; [split; [exact Hf3 | reflexivity] |].
          split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
          split; [destruct Hvr3 as (_ & Efd & _); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 Hwok0)|].
          intros bs off' ua Eu _. rewrite Eoff in Eu. discriminate.
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc3. }
      intros [g4 r4] st5 ms5 Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & m4 & Ems &
                         Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
      subst ms5. destruct HR4 as (((He0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr014 & Hsz4 & Hxp4 & Hai4
                                  & Hdir4 & Hr04 & Hs04).
      cbn [fst snd] in *.
      replace (ret_pc (Z_to_bv 64 125224)) with (Z_to_bv 64 125224) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st3 st5 m m3 m4 sp jk3 ra s0 s1 s2 s3 Hfr3 Hfr4 FR3 Hab3 Esp) as (Hfr5 & FR5 & Hab5).
      cbv beta iota. rewrite Hs04. change (0 =? 0) with true. cbv iota. rewrite gret_mret. apply implM_ret.
      pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
      pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 [Hnz4 Hhi4]].
      pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
      destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                         & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
      pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
      pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR5) as KFR5.
      pose proof (keep_intro _ Hab5) as KHab5. pose proof (keep_intro _ Hfr5) as KHfr5.
      pose proof (keep_intro _ Henv4) as KHenv4.
      clear Hfields4 Hmem4 Hz4 FR5 Hab5 Hfr5.
      unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
      (* lwu a2,144(s0); ld a0,48(s0); beqz a2: nothing left, 0x1ea30 *)
      zstep. rewrite Hs04, (zx32_wz_c3 0) by lia. zstep. zstep. first [if_lit | brf Kz].
      (* sd a0,136(s0): next_in = in *)
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl usegs mm) as WMz end.
      zstep.
      set (g2 := set_src (SrcIn 0) g4).
      unfold keep in Kfields4, Kmem4, Kz4, KFR5, KHab5, KHfr5, KHenv4.
      lazymatch type of MUz with munch _ _ ?mm =>
        assert (Hrel5 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g4)) g2);
        [ eapply (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                    m4 mm g4 g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                    p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
            [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
            | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
              intros x Hx; cbn in Hx |- *; split; [lia | exact I]
            | exact WMz
            | rewrite <- Hfile4; unfold gz_head; exact Hhead4
            | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
            | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
              refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
              [ intros C; exfalso; apply C; exact Hs04
              | intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Hs04 Hm) ]
            | exact Hs04
            | .. ]; reflexivity
        | ];
        assert (Hf5 : gzf' st5 mm file (Some g2));
        [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
          intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
        | ];
        destruct (vp_own_step c s st5 m m4 mm (owned dblocks iblocks (Some g4)) sp tp lo [(file + 136, file + 184)]
                    jk3 ra s0 s1 s2 s3 KHenv4 KHfr5 KFR5 KHab5 Esp MUz) as (Henv6 & Hfr6 & FR6 & Hab6);
          [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
            rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
          | exact WMz | assumption | ]
      end.
      assert (A0 : s_ain (g_strm g2) = 0) by exact Hs04.
      assert (Hwi5 : wr_c3 g2).
      { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
        intros _. split; [exact Hfr4'|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
        split; [exists 0; reflexivity|].
        split; [exact Hmsg4 | split; [exact Hout4| split; [intros Ha; exfalso; exact (Ha A0)|]]].
        pose proof Hwb4 as (_ & _ & _ & _ & Hsw4). exact (Hsw4 Hszw3). }
      assert (Hvr5 : vp_rel g g2).
      { destruct Hwb4 as (Em4 & Efd4 & _). destruct Hvr3 as (V1 & V2 & V3 & V4).
        split; [change (g_mode g4 = g_mode g); rewrite Em4; exact V1|].
        split; [change (g_fd g4 = g_fd g); rewrite Efd4; exact V2|].
        split; [change (gz_used g4 <= gz_used g + SN_TEXT_MAX); rewrite Hused4; exact V3|].
        change (x_pos (g_x g) <= x_pos (g_x g4)). rewrite Hxp4. exact V4. }
      eapply evt_mono.
      { apply (vp_tA34 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g2 st5 _
                 (Z_to_bv 64 inp4) Hag).
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc4|]. split; [exact Henv6|]. split; [exact Hfr6|].
        split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5| exact Hab6]. }
      intros ms' HV. unfold vp_JV. cbn [fst snd].
      split; [reflexivity|].
      split; [change (g_size g4 = g_size g1); exact (Hsz4 Hsz1)|].
      split; [change (g_mode g4 = g_mode g1); destruct Hwb4 as (Em4 & _); exact Em4|].
      split; [exact Hused4|]. split; [exact Hxp4|].
      split; [right; split; [exact Hs04 | reflexivity]|].
      exists (Z_to_bv 64 inp4). split; [intros C; exfalso; exact (C Hs04) | exact HV].
Qed.

(** After gz_error(state, Z_OK, NULL): at 0x1e880, s0 the file, s1 the format, s2 the va_list. *)
Definition vp_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1e8ac
    (fun r8 r9 r18 _ _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Fm /\ r18 = Z_to_bv 64 VA) g' s' ms'
  /\ g_size g' = g_size gE /\ keeps_hd gE g'.

(** From 0x1e868 (the frame pushed, the entry tests passed): gz_error(state, Z_OK, NULL), gz_init, gz_zero, the
    first vacate, the text, the second vacate. *)
Lemma vp_main : forall (g : G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) ms,
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> gz_room (Some g) SN_TEXT_MAX ->
  api_ok (Some g) -> g_mode g = GZ_WRITE -> not_writing g = false ->
  env c s m (owned dblocks iblocks (Some g)) sp tp lo ->
  fmt_in usegs m Fm VA fmt -> vargs usegs m (bv_unsigned sp) VA slots args -> wr_okf wr_ok s (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1e894
        (fun r8 _ _ _ _ a1 a2 _ _ => r8 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 Fm /\ a2 = Z_to_bv 64 VA) g s ms ->
  implM usegs (gzvprintf gops gfuel (Some g) fmt args) s
    (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof using Hmmv_nn Hstk_nn Hstk_mmv Hstk_vsn Hstk_comp Hstk_zero Hstk_init Hmmv Hvsn Hcomp Hzero Hinit Hwr_frame Hzri_keeps Hzrd_keeps Hzri_frame Hzrd_frame Hlaws mmv_stk vsn_stk client Halign gbind_mbind gret_mret vac_stk ERR Hvac Hstk_err Hstk_vac Hvac_nn.
  intros g file Fm VA fmt args slots out ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms
         Hgv Hsh Hlen Hroom Hapi Hmw Hnw Henv Hfmt Hva Hwok Hlo Hsp HJ.
  pose proof again_of_ok_c3 as Hag.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. pose proof Hst as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_error) as Hsn_e. pose proof (Hstk_nn FGz_init) as Hsn_i.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  pose proof (Hwok g eq_refl Hmw) as Hwok0.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & jk1 & -> & (Er8 & Eb1 & Eb2) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b1 b2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
  pose proof (keep_intro _ Hfmt) as Kfmt. pose proof (keep_intro _ Hva) as Kva. clear Hfmt Hva.
  unfold implM. apply impl_from_evt.
  (* mv s1,a1; mv s2,a2; mv a0,s0; li a1,0; li a2,0; jal gz_error *)
  do 6 zstep. ileave.
  unfold gzvprintf. rewrite Hnw. cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
    pose proof Kmem1 as (_ & _ & _ & Hpth1 & _).
    assert (HA0 : 0 < addr (g_self g)) by lia.
    assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
    rewrite Hfile1 in Kzs1, Kz1.
    destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
    pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                  pad01 pad11 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 HAhi Hplen
                  (path_in_nomsg dblocks iblocks g) (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok
                  (msg_rng addr dblocks iblocks g Hrng1)) as EC.
    cbv zeta in EC. unfold call_contract in EC.
    pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
    eapply implM_mono.
    { change (Z_to_bv 64 97420) with (Z_to_bv 64 (gzio_pc_u FGz_error)).
      eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc1].
      - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpth1) Hpath)|].
        split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (w0 & w1 & w2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
    destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
    pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
    replace (ret_pc (Z_to_bv 64 125100)) with (Z_to_bv 64 125100) by (apply bv_eq; vm_compute; reflexivity).
    destruct (vp_call_step c s s st2 m m1 m2 sp jk1 ra s0 s1 s2 s3 Hfr1 Hfr2 FR1 Hab1 Esp) as (Hfr3 & FR3 & Hab3).
    pose proof (rel_err0_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
                  _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                  pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
    rewrite <- Hfile1 in Hrel2.
    assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
    { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
      split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
      unfold GZ_STATE_SIZE. split; lia. }
    assert (Hwi2 : wr_c3 (set_msg None (set_err err' (set_have have' g))))
      by exact (wr_c3_of_api _ (api_ok_err0 g have' err' Hmw Hapi)).
    unfold vp_E. split; [| split; [reflexivity | repeat split]].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; reflexivity]|]. split; [exact Hfc2|]. split; [exact Henv2|].
    split; [exact Hfr3|]. split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hwi2|].
    split; [| exact Hab3].
    split; [reflexivity|]. split; [reflexivity|]. split; [unfold gz_used; cbn; unfold SN_TEXT_MAX; lia | cbn; lia]. }
  intros gE1 st1 ms1 HE. destruct HE as (HE & EszE & HkE).
  pose proof (gz_room_ok g SN_TEXT_MAX Hgok Hroom) as Hrm.
  assert (HmE1 : g_mode gE1 = GZ_WRITE) by (destruct HkE as (E & _); rewrite E; exact Hmw).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_J1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { destruct HE as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & v3 & v4
                    & v5 & v6 & F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                    & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 gE1 eq_refl) as [HgokE _].
    pose proof HgokE as HgE. gz_ok_parts HgE.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. brf Ks.
    - ileave. replace (g_size gE1 =? 0) with false.
      2:{ symmetry. apply Z.eqb_neq. intros E. apply Ks. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret. apply evt_done. unfold vp_J1. cbn [fst snd]. change (0 =? -1) with false.
      cbv iota.
      split; [| split; [intros E; apply Ks; rewrite E; reflexivity | exact HkE]].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
      split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
    - rename Ks into Hs0.
      pose proof Hwi2 as (Hsrc2 & Hwa2 & _).
      destruct (Hwa2 HmE1) as (Hfs0 & _ & _ & Hmsg0 & _).
      destruct (proj1 Hfs0 Hs0) as (HainZ & HzZ).
      assert (Hout0 : g_direct gE1 <> 0 -> b_ptr (g_out gE1) = None) by (intros D; exact (proj1 (proj2 Hfs0 D))).
      zstep. zstep. ileave.
      replace (g_size gE1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs0).
      eapply implM_post_evt_c3.
      { pose proof (Hinit gE1 file Hs0 HmE1 HainZ HzZ Hout0 Hmsg0) as HI. unfold gz_contract, call_contract in HI.
        cbn [gzio_pc_u] in HI.
        eapply HI.
        - exact Henv2.
        - split; [exact Hf2 | reflexivity].
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hr01 & Efd3 & Emd3 & Eain3 & Exp3 & Esk3 & Eskp3 & Esrc3
                       & _ & Hszw3).
      assert (A0 : s_ain (g_strm (fst r)) = 0) by (rewrite Eain3; exact HainZ).
      assert (Hwi3 : wr_c3 (fst r)).
      { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
        intros _. split; [exact Hfs3|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
        split; [destruct (srcin_of_c3 gE1 Hwi2 HmE1) as (off & Eo); exists off; rewrite Esrc3; exact Eo|].
        split; [exact Hmsg3 | split; [exact Hout3| split; [intros Ha; exfalso; exact (Ha A0)| exact Hszw3]]]. }
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hvr2 as (E1 & E2 & E3 & E4). split; [rewrite Emd3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [unfold gz_used in *; rewrite Exp3, Esk3, Eskp3; lia | rewrite Exp3; exact E4]. }
      assert (Hkh3 : keeps_hd g (fst r)).
      { destruct HkE as (K1 & K2 & K3 & K4 & K5). split; [rewrite Emd3; exact K1|]. split; [rewrite Efd3; exact K2|].
        split; [rewrite Esk3; exact K3|]. split; [rewrite Eskp3; exact K4 | rewrite Exp3; exact K5]. }
      replace (ret_pc (Z_to_bv 64 125116)) with (Z_to_bv 64 125116) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st1 st' m m2 m3 sp jk2 ra s0 s1 s2 s3 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      destruct Hr01 as [[Er Hsz3]|Er]; rewrite Er in He0; subst e0.
      + zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (0 =? -1) with false. cbv iota.
        split; [| split; [exact Hsz3 | exact Hkh3]].
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      + zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4. }
  intros [g0 r0] st2 ms2 HJ1. unfold vp_J1 in HJ1. cbn [fst snd] in HJ1. cbv beta iota.
  destruct (r0 =? -1) eqn:E0.
  { rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g0 st2 ms2 Henv Hlo48 Hlo0 Hmw
             HJ1). }
  destruct HJ1 as (HJ1 & Hsz0 & Hkh0). destruct Hkh0 as (Ekm & Ekf & Eks & Eksk & Ekp).
  assert (Hmw0 : g_mode g0 = GZ_WRITE) by (rewrite Ekm; exact Hmw).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_J2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { destruct HJ1 as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & v3 & v4
                     & v5 & v6 & F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                     & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 g0 eq_refl) as [Hgok2 _].
    pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    pose proof Hfields2 as Hfs2. destruct Hfs2 as (_ & _ & _ & _ & _ & Hfskip & _). subst skip2.
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    zstep. zstep. brf Kk.
    - ileave. unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with false by (rewrite Kk; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold vp_J2. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      split.
      + unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
        split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
      + split; [exact Hsz0|]. split; [exact Hmw0|].
        split; [rewrite (gz_used_ok g0 Hgok2), (gz_used_ok g Hgok); lia|]. lia.
    - zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk).
      destruct (proj1 (proj2 Hwi2) Hmw0) as (Hfs1 & Hroom1 & _ & Hmsg1 & Hout1 & _).
      eapply implM_post_evt_c3.
      { pose proof (Hzero g0 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - lia.
        - exact Hmw0.
        - clear HZ. unfold SN_TEXT_MAX in Hrm. rewrite Ekp, Eksk. lia.
        - exact Hfs1.
        - exact Hmsg1.
        - exact Hout1.
        - exact (proj1 Hwi2).
        - exact Hroom1.
        - exact Henv2.
        - split; [split; [exact Hf2 | reflexivity] |].
          rewrite Ekf. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok0).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hwb3 & Hus3 & Hr01 & _ & Hxl3 & Hxp3 & Hsz3 & Hai3
                       & Hok3 & _).
      replace (ret_pc (Z_to_bv 64 125140)) with (Z_to_bv 64 125140) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st2 st' m m2 m3 sp jk2 ra s0 s1 s2 s3 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      pose proof (Hok3 Hsz0) as Er. rewrite Er in He0. rewrite gzw_wz in He0. subst e0.
      assert (Hwi3 : wr_c3 (fst r)).
      { apply (wr_c3_back_c3 g0 (fst r) Hwb3 Hwi2 Hroom1 Hfs3 Hmsg3 Hout3).
        intros _ Ha. exfalso. exact (Ha (Hai3 Er)). }
      destruct (Hxp3 Er) as (Exr & Esr).
      assert (Hgok3 : gz_ok (fst r)) by exact (proj1 (proj2 Hf3 (fst r) eq_refl)).
      assert (Hur : gz_used (fst r) = x_pos (g_x g0) + g_skip g0) by (rewrite (gz_used_ok _ Hgok3), Exr, Esr; lia).
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hwb3 as (Em3 & Efd3 & _). destruct Hvr2 as (E1 & E2 & _ & E4).
        split; [rewrite Em3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [rewrite Hur, (gz_used_ok g Hgok); unfold SN_TEXT_MAX; lia|]. rewrite Exr. lia. }
      zstep. zstep. first [if_lit | brf Kr].
      apply evt_done. unfold vp_J2. rewrite Er. change (0 =? -1) with false. cbv iota.
      split.
      * unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      * split; [rewrite (Hsz3 Hsz0); exact Hsz0|].
        split; [destruct Hwb3 as (Em3 & _); rewrite Em3; exact Hmw0|].
        split; [rewrite Hur, (gz_used_ok g Hgok); lia|].
        rewrite Exr. lia. }
  intros [g1 r1] st3 ms3 HJ2. unfold vp_J2 in HJ2. cbn [fst snd] in HJ2. cbv beta iota.
  destruct (r1 =? -1) eqn:E1.
  { rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g1 st3 ms3 Henv Hlo48 Hlo0 Hmw
             HJ2). }
  destruct HJ2 as (HJ2 & Hsz1 & Hmd1 & Hus1 & Hps1).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_JV ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1).
  { exact (vp_vac g g1 file Fm VA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo _ st3 ms3
             Henv Hlo Hsp Hwok0 HJ2 Hsz1 Hmd1). }
  intros [gv vr] st4 ms4 HV.
  destruct HV as (Evr & Eszv & Emdv & Eusv & Expv & Hgv1 & R0 & HR0 & HV). cbn [fst snd] in *. subst vr.
  cbv beta iota.
  rewrite andb_false_r. cbn [andb].
  unfold vp_V1 in HV.
  assert (Hgokv : gz_ok gv) by (destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)); eapply vp_at_gzok; exact HV).
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eea.
  { rewrite gret_mret. apply implM_ret.
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HErrv & _).
    unfold in_int in HErrv.
    eapply vp_epi; [exact Henv | exact (proj2 Rsp) | exact Hlo48 | exact Hlo0 | exact Hmw | lia | exact HV]. }
  assert (Hszv : g_size gv <> 0) by (rewrite Eszv; exact Hsz1).
  assert (Hmdv : g_mode gv = GZ_WRITE) by (rewrite Emdv; exact Hmd1).
  assert (Hszb : g_size gv <= 32256).
  { pose proof HV as HV0. destruct HV0 as (ra4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hwi4 & _).
    destruct (szw_of_c3 gv Hwi4 Hmdv) as [E|E]; [exfalso; exact (Hszv E)|].
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & HW & _). lia. }
  destruct HV as (ra4 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & w3 & w4 & w5
                  & w6 & F4 & fc4 & m4 & jk4 & -> & (Eq8 & Ed0 & Ed2 & Ed4) & Hfc4 & Henv4 & Hfr4 & FR4 & Hf4 & Hwi4 & Hvr4
                  & Hab4).
  subst q8 d0 d2 d4.
  pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
  pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 gv eq_refl) as [Hgok4 [Hnz4 Hhi4]].
  pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
  destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4 & ao4
                     & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
  pose proof Hfields4 as Hfd4. destruct Hfd4 as (Hfin4 & _ & _ & _ & _ & _ & Hfni4 & _).
  destruct (Hfin4 Hszv) as (pin4 & Epin4 & Einp4).
  pose proof Hwi4 as (Hsrc4 & Hwa4 & Hflat4).
  assert (Eia4 : in_addr gv = inp4) by (unfold in_addr; rewrite Epin4; symmetry; exact Einp4).
  pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
  pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR4) as KFR4. pose proof (keep_intro _ Hab4) as KHab4.
  pose proof (keep_intro _ Hzs4) as KZs4.
  clear Hfields4 Hmem4 Hz4 FR4 Hab4.
  unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
  assert (Husv : gz_used gv <= gz_used g) by (rewrite Eusv; exact Hus1).
  assert (Hpsv : x_pos (g_x gv) + SN_TEXT_MAX <= POS_MAX) by (rewrite Expv; exact Hps1).
  unfold implM. apply impl_from_evt.
  (* 0x1e968: lwu s1,144(s0); bnez s1 *)
  zstep. rewrite zx32_wz_c3 by lia. zstep. brf Ka.
  - assert (Ka' : s_ain (g_strm gv) <> 0) by (intros E; apply Ka; rewrite E; reflexivity).
    destruct (Hsrc4 Ka') as [off Eoff].
    assert (Eo0 : in_off gv = 0) by exact (Hflat4 Hmdv Ka').
    assert (Ezo : off = 0) by (unfold in_off in Eo0; rewrite Eoff in Eo0; exact Eo0). subst off.
    specialize (Hfni4 Ka'). rewrite Eoff in Hfni4.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ka').
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM usegs (vp_body14 fmt args gv) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt, KFR4, KHab4, KZs4.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ gv st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [split; [reflexivity|]; split; [reflexivity|]; split; [rewrite (HR0 Ka'), Eo0, Z.add_0_r; reflexivity|];
              split; reflexivity|].
      split; [exact Hfc4|]. split; [exact Henv4|]. split; [exact Hfr4|]. split; [exact KFR4|]. split; [exact Hf4|].
      split; [exact Hwi4|]. split; [exact Hvr4|]. exact KHab4.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + exact Eoff.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS]. pose proof (rw_cells_hd_c3 _ _ _ _ KZs4) as Hz1'.
      replace (in_addr gv + in_off gv) with ni4; [exact Hz1'|].
      rewrite Eia4, Eo0, Hfni4. lia.
    + exact Hwok0.
  - assert (Ka' : s_ain (g_strm gv) = 0) by (first [exact Ka | kclean Ka; lia]).
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl usegs mm) as WMz end.
    zstep.
    set (g2 := set_src (SrcIn 0) gv).
    unfold keep in Kfields4, Kmem4, Kz4, KFR4, KHab4, KZs4.
    lazymatch type of MUz with munch _ _ ?mm =>
      assert (Hrel5 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self gv)) g2);
      [ eapply (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                  m4 mm gv g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                  p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
          [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
          | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
            intros x Hx; cbn in Hx |- *; split; [lia | exact I]
          | exact WMz
          | rewrite <- Hfile4; unfold gz_head; exact Hhead4
          | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
          | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
            refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
            [ intros C; exfalso; apply C; exact Ka'
            | intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Ka' Hm) ]
          | exact Ka'
          | .. ]; reflexivity
      | ];
      assert (Hf5 : gzf' st4 mm file (Some g2));
      [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
        intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
      | ];
      destruct (vp_own_step c s st4 m m4 mm (owned dblocks iblocks (Some gv)) sp tp lo [(file + 136, file + 184)]
                  jk4 ra s0 s1 s2 s3 Henv4 Hfr4 KFR4 KHab4 Esp MUz) as (Henv5 & Hfr5 & FR5 & Hab5);
        [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
          rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
        | exact WMz | assumption | ]
    end.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with true by (rewrite Ka'; reflexivity).
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM usegs (vp_body14 fmt args g2) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ g2 st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [split; [reflexivity|]; split; [reflexivity|];
              split; [unfold in_addr; cbn; rewrite Epin4;
                      first [rewrite Einp4; reflexivity | rewrite <- Einp4; reflexivity | f_equal; lia]|];
              split; reflexivity|].
      split; [exact Hfc4|]. split; [exact Henv5|]. split; [exact Hfr5|]. split; [exact FR5|]. split; [exact Hf5|].
      split; [| split; [exact Hvr4 | exact Hab5]].
      apply (wr_c3_in0_c3 gv g2 Hwi4 Hszv); try reflexivity.
      change (s_ain (g_strm g2)) with (s_ain (g_strm gv)). change (g_size g2) with (g_size gv). rewrite Ka'. lia.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + reflexivity.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS].
      lazymatch goal with Hz' : rw_cells _ ?mm (file + 136) (C8 (Z_to_bv 64 inp4) :: _) |- rw_cells _ ?mm _ _ =>
        pose proof (rw_cells_hd_c3 _ _ _ _ Hz') as Hz1' end.
      replace (in_addr g2 + in_off g2) with inp4; [exact Hz1'|].
      unfold in_addr, in_off. cbn. rewrite Epin4. cbn. lia.
    + exact Hwok0.
Qed.

Theorem gzvprintf_ok_u :
  gzvprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof using Hmmv_nn Hstk_nn Hstk_mmv Hstk_vsn Hstk_comp Hstk_zero Hstk_init Hmmv Hvsn Hcomp Hzero Hinit Hwr_frame Hzri_keeps Hzrd_keeps Hzri_frame Hzrd_frame Hlaws mmv_stk vsn_stk client Halign gbind_mbind gret_mret vac_stk ERR Hvac Hstk_err Hstk_vac Hvac_nn.
  unfold gzvprintf_stmt, gz_contract, call_contract. intros f file Fm VA fmt args slots out Hgv Hsh Hlen Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hfmt & Ha1 & Ha2 & Hva & Hwok) Hlo Hsp Hfc.
  subst a1 a2. unfold gzio_pc_u.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_init) as Hsn_i.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hva) as Kva. clear Hva.
  pose proof (keep_intro _ Hfmt) as Kfmt. clear Hfmt.
  pose proof (keep_intro _ Henv) as KHenv.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 6 zstep.
  unfold keep in KHenv.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Henv1 : env c s mm (owned dblocks iblocks f) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo KHenv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp [])
      by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I])
  end.
  unfold keep in Kf.
  destruct f as [g|].
  2:{ (* NULL: -2 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    ileave. unfold gzvprintf. rewrite gret_mret. apply implM_ret.
    zstep. zstep. first [if_lit | br K].
    unfold vp_Q. eapply vp_epi0; [exact KHenv | exact Hlo48 | exact Hlo0 |].
    do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|].
    apply (vp_res_same None _ _ _ _ _ Hapi); [unfold Z_STREAM_ERROR; lia |].
    split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]. }
  (* a handle: its address is not NULL, and 8-aligned *)
  destruct (proj2 Kf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof (again_of_ok_c3 g Hgok) as Hag0. unfold in_int in Hag0.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Kf as Kf0. destruct Kf0 as [[Hfile0 _] _].
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile0 in Hal.
  clear Hfile0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Hf1 : gzf' s mm file (Some g)) end.
  { eapply (gzf_frame_c3 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
      [exact Kf | exact Hapi | exact MU | exact WM | apply stack_disj_c3; exact Hssep]. }
  clear MU WM.
  pose proof (wr_c3_of_api g Hapi) as Hwi.
  assert (Hvr0 : vp_rel g g).
  { split; [reflexivity|]. split; [reflexivity|]. split; [unfold SN_TEXT_MAX; lia | lia]. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz.
  apply head_again_c4 in Hhead.
  (* li a3,-2; beqz a0; mv s0,a0; and a0,a0,7; bnez a0 *)
  zstep. zstep. br K0.
  zstep. zstep. zstep. ubr KA.
  (* mode: lw a0,24(s0); lui; addw; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { ileave. unfold gzvprintf. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret.
    eapply vp_epi_same; [exact KHenv | exact Hlo48 | exact Hlo0 | exact Hapi | unfold Z_STREAM_ERROR; lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
    split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* err: lw a0,120(s0); beqz a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    clear K3.
    ileave. unfold keep in Kfmt, Kva.
    eapply (vp_main g file Fm VA fmt args slots out); [exact Hgv | exact Hsh
           | exact Hlen | exact Hroom | exact Hapi | exact Hmw | unfold not_writing; rewrite Hmw, Hew; reflexivity
           | exact KHenv | exact Kfmt | exact Kva | exact Hwok | exact Hlo | exact Hsp |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; reflexivity]|].
    split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
  - (* an error: again, lw a0,76(s0); beqz a0 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + ileave. unfold gzvprintf. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K3. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi_same; [exact KHenv | exact Hlo48 | exact Hlo0 | exact Hapi | unfold Z_STREAM_ERROR; lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
      split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
    + assert (Hnw : not_writing g = false).
      { unfold not_writing. rewrite Hmw.
        replace (g_err g =? Z_OK) with false
          by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
        replace (g_again g =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
        reflexivity. }
      ileave. unfold keep in Kfmt, Kva.
      eapply (vp_main g file Fm VA fmt args slots out); [exact Hgv | exact Hsh
             | exact Hlen | exact Hroom | exact Hapi | exact Hmw | exact Hnw
             | exact KHenv | exact Kfmt | exact Kva | exact Hwok | exact Hlo | exact Hsp |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; reflexivity]|].
      split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
Qed.

End V.
