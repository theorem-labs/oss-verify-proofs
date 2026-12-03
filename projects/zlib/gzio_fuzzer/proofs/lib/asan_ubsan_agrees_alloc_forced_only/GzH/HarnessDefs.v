(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The switch's 26 targets (case [c] of [op % 26]), as the image's jump table gives them. *)
Definition jt_list : list Z :=
  [92692; 93148; 93056; 93108; 92904; 93204; 93244; 93128; 93288; 93000; 93268; 92748; 92988; 93232; 92736;
   93096; 92712; 93176; 93256; 93316; 93192; 93216; 93308; 93348; 93048; 93028].
Definition jt (c : Z) : Z := nth (Z.to_nat c) jt_list 0.

Definition loop_head := 0x169e0%Z.   (* lbu a0, 0(s3) *)
Definition loop_join := 0x16f44%Z.   (* li s4, 0 *)
Definition loop_exit := 0x170f8%Z.   (* mv a0, s1; gzclose *)

(** The operations still to run: both decoded ones at the first ([S _]), the second one at the second ([O]). *)
Definition ops_k (k : nat) (d1 : list Z) : list gop :=
  match k with
  | O => match dec_op d1 with None => [] | Some (o, _) => [o] end
  | S _ => ops_of d1
  end.

Lemma ops_of_cons : forall b d', ops_of (b :: d') =
  fst (dec_op_body (b mod 26) d') :: ops_k 0 (snd (dec_op_body (b mod 26) d')).
Proof.
  intros b d'. unfold ops_of, ops_k. cbn [dec_op]. destruct (dec_op_body (b mod 26) d') as [o d2]. cbn [fst snd].
  destruct (dec_op d2) as [[o2 ?]|]; reflexivity.
Qed.

Lemma ops_k0_cons : forall b d', ops_k 0 (b :: d') = [fst (dec_op_body (b mod 26) d')].
Proof. intros b d'. unfold ops_k. cbn [dec_op]. destruct (dec_op_body (b mod 26) d'). reflexivity. Qed.

(** The harness's own memory at the loop's points: its frame (the probe word and junk, the sealed name, four junk
    bytes, the 13 saved registers) and the mode cell.  The probe word is zero until case 2 spills s10 there (the
    patched harness's register allocation). *)
Definition hcells (m : mem) (sp0 : word) (rsav : list word) : Prop :=
  (exists z j1, rw_cells psegs m (bv_unsigned sp0 + -144) [C8 z; CB 16 j1])
  /\ rw_cells psegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ (exists j2, rw_cells psegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2])
  /\ rw_cells psegs m (bv_unsigned sp0 + -104) (map C8 rsav)
  /\ (exists cb, rw_cells psegs m (bv_unsigned sp0 + -160) [CB 16 cb])
  /\ length rsav = 13%nat.

(** The saved registers in their frame slots: s11 at sp+40 up to ra at sp+136. *)
Definition rsav_of (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) : list word :=
  [s11o; s10o; s9o; s8o; s7o; s6o; s5o; s4o; s3o; s2o; s1o; s0o; ra0].

Section Defs.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable GZ_STACK : Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

(** fuzz_one after its operations: gzclose, remove, the mode cell's end, the result. *)
Definition epik (x : option G * bool) : M St Z :=
  let (file', stop) := x in
  gbind gops (gzclose gops gfuel file')
    (fun _ => gbind gops (remove_path gops hops GZIO_NAME)
                (fun _ => gbind gops (h_vla_close hops) (fun _ => gret gops (if stop then -1 else 0)))).

(** The world at the loop's points, at the mode cell's stack pointer: the entry's [env] and the frame since,
    [env] now with the handle [r] at [file] (reading or writing, as gzopen made it, with the API's handle
    invariant GzContracts.api_ok), the harness's cells, the
    input [rest] still to decode at [dp], and the stack bounds. *)
Definition hworld (c : Cl) (s0st : St) (m00 : mem) (lo : Z) (sp0 tp : word) (rsav : list word)
    (s : St) (m : mem) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  env c s0st m00 [] sp0 tp lo /\ frame c s0st s m00 m sp0 []
  /\ env c s m (owned r) (wz (bv_unsigned sp0 + -160)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ hcells m sp0 rsav
  /\ bytes_at psegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ client c s (wz (bv_unsigned sp0 + -160)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo /\ zlen rest < 2 ^ 31
  /\ lo + GZ_STACK + 131072 <= bv_unsigned sp0 /\ bv_unsigned sp0 mod 16 = 0 /\ bv_unsigned sp0 <= 2 ^ 47.

Local Notation Q ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo :=
  (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo).

(** The epilogue, from the loop's exit with the result in s4 (GzH/HarnessEpi). *)
Definition epi_stmt : Prop :=
  forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (f : option G) (file dp : Z) (rest : list Z) (stop : bool)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m f file dp rest ->
  gz_room f 0 -> frm0 fc ->
  implM psegs (epik (f, stop)) s (Q ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v
             (wz (if stop then -1 else 0)) s5v s11v s6v s7v s9v (wz (bv_unsigned sp0 + -144)) s10v t3 t4 t5 t6)
        F (wz loop_exit) fc None m (seg_rom psegs)).

(** The lower room: [x.pos], where negative, is at least [k] above [- POS_MAX] (gzungetc lowers it by one, and
    a call by at most one below min(0, old): [GzContracts.gz_step]). *)
Definition gz_low (f : option G) (k : Z) : Prop :=
  forall g, f = Some g -> - POS_MAX + k <= Z.min 0 (x_pos (g_x g)).

(** The room a handle has at the loop's points: at the [k]-th operation from the end, [k * 2^61] above its
    position and as much below it. *)
Definition hroom (k : nat) (r : option G) : Prop := gz_room r (Z.of_nat k * 2 ^ 61) /\ gz_low r (Z.of_nat k * 2 ^ 61).

(** The room an operation of the [k]-th iteration starts with: 2^32 more above (an operation moves the position
    up by at most 2^32) and 1 more below (down by at most 1); [k] is at most 1 (the loop's two iterations), so
    the room above never exceeds POS_MAX (gz_step's used clause counts from [max 0 used]). *)
Definition croom (k : nat) (r : option G) : Prop :=
  gz_room r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) /\ gz_low r (Z.of_nat k * 2 ^ 61 + 1) /\ (k <= 1)%nat.

Lemma gz_low_mono : forall (f : option G) a b, b <= a -> gz_low f a -> gz_low f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

(** The lower room gzungetc takes ([GzReadContracts.gzungetc_stmt]). *)
Lemma croom_low : forall (k : nat) (f : option G), croom k f -> forall g, f = Some g -> - POS_MAX < x_pos (g_x g).
Proof.
  intros k f [_ [L _]] g Hg. specialize (L g Hg).
  assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]). lia.
Qed.

(** The next iteration's start from this one's end. *)
Lemma croom_of_hroom : forall (k : nat) (f : option G), hroom (S k) f -> (k <= 1)%nat -> croom k f.
Proof.
  intros k f [U L] Hk.
  assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
  split; [| split; [| exact Hk]]; intros g Hg; [specialize (U g Hg) | specialize (L g Hg)]; rewrite ?E61, ?E32 in *;
    lia.
Qed.

(** Where an operation of the [k]-th iteration leaves the machine: at the join (0x16ee0) with the loop's
    registers and the input [rest'] still to decode at [dp'], or, for an operation that ends the call
    ([goto exit]), at the exit with -1 in s4.  [x] is run_op's result: the handle and the stop flag. *)
Definition at_join (k : nat) (c : Cl) (s0st : St) (m00 : mem) (lo : Z) (sp0 gp tp : word) (rsav : list word)
    (dp' : Z) (rest' : list Z) (x : option G * bool) (s' : St) (ms' : machine_state) : Prop :=
  exists (file' : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s9v s10v s11v t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m' : mem),
    hworld c s0st m00 lo sp0 tp rsav s' m' (fst x) file' dp' rest' /\ frm0 fc /\ hroom k (fst x)
    /\ if snd x
       then ms' = MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
                          s2v s3v (wz (-1)) s5v s11v s6v s7v s9v (wz (bv_unsigned sp0 + -144)) s10v t3 t4 t5 t6)
                      F (wz loop_exit) fc None m' (seg_rom psegs)
       else ms' = MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
                          (wz dp') s3v s4v (wz 26) s11v (wz (zlen rest')) (wz (Z.of_nat k))
                          (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
                      F (wz loop_join) fc None m' (seg_rom psegs).

(** Case [cs] of the switch, from its target with the operation's byte [b] (b mod 26 = cs) consumed, to the
    join or the exit: an implM of run_op on the decoded operation.  The registers are the loop's (the patched
    harness's allocation): s0 the frame, s1 the handle, s3 at the operation byte, s5 26, s8 the iteration, s10 the
    mode cell's stack pointer, s9 79, s11 the jump table, s6 the input left with the byte, s7 and s2 without it. *)
Definition case_stmt (cs : Z) : Prop :=
  forall (k : nat) (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z) (sp0 gp tp : word) (rsav : list word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (k <= 1)%nat -> b mod 26 = cs ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  implM psegs (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_join k c s0st m00 lo sp0 gp tp rsav
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) (wz (zlen d')) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz (jt cs)) fc None m (seg_rom psegs)).

End Defs.
