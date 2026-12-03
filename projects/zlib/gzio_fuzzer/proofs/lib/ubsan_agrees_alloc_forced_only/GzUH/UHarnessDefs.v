(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition harness_entry := 0x16b60%Z.

(** The switch's 26 targets (case [c] of [op % 26]), as the image's jump table gives them. *)
Definition jt_list : list Z :=
  [93400; 93960; 93844; 93904; 93636; 94024; 94064; 93932; 94116; 93772; 94088; 93472; 93760; 94052; 93460;
   93892; 93428; 93996; 94076; 94152; 94012; 94036; 94144; 94192; 93836; 93808].
Definition jt (c : Z) : Z := nth (Z.to_nat c) jt_list 0.

Definition TABLE := 0x10788%Z.
Definition loop_head := 0x16c94%Z.   (* addi s2, s3, 1 *)
Definition loop_join := 0x17468%Z.   (* li s4, 0 *)
Definition loop_exit := 0x17490%Z.   (* mv a0, s1; gzclose *)
Definition trap_pc := 0x174e8%Z.     (* unimp *)

(** The operations [dec_plan] decodes from the input after the mode byte (GzH/HarnessPro's text). *)
Definition ops_of (d1 : list Z) : list gop :=
  match dec_op d1 with
  | None => []
  | Some (o1, d2) => match dec_op d2 with None => [o1] | Some (o2, _) => [o1; o2] end
  end.

Lemma p_ops_cons : forall b d', p_ops (dec_plan (b :: d')) = ops_of d'.
Proof.
  intros b d'. unfold dec_plan, ops_of. cbn [dec_mode].
  destruct (dec_op d') as [[o1 d2]|]; [destruct (dec_op d2) as [[o2 ?]|]|]; reflexivity.
Qed.

Lemma p_ops_nil : p_ops (dec_plan []) = ops_of [].
Proof. reflexivity. Qed.

(** What a stack cell's bytes may be (GzH/HarnessPro's text). *)
Definition vla_ok (i : vla_init) (bs : list Z) : Prop :=
  match i with
  | VCopy v => exists J, bs = vla_bytes v J
  | VZero v => bs = vla_bytes v []
  | VNone sz => zlen bs = sz
  end /\ Forall (fun c => 0 <= c < 256) bs.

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

(** The harness's own memory at the loop's points: its frame (the probe word, ~(sp0 - 144), the stack pointer
    after the frame, 32 bytes of locals and junk, the sealed name, four junk bytes, the 13 saved registers) and
    the mode cell. *)
Definition hcells (m : mem) (sp0 : word) (rsav : list word) : Prop :=
  (exists z j1, rw_cells usegs m (bv_unsigned sp0 + -176)
                  [C8 z; C8 (wz (Z.lnot (bv_unsigned sp0 + -144))); C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1])
  /\ rw_cells usegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ (exists j2, rw_cells usegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2])
  /\ rw_cells usegs m (bv_unsigned sp0 + -104) (map C8 rsav)
  /\ (exists cb, rw_cells usegs m (bv_unsigned sp0 + -192) [CB 16 cb])
  /\ length rsav = 13%nat.

(** The saved registers in their frame slots: s11 at sp+72 up to ra at sp+168. *)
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
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

(** The harness's return (GzH/HarnessPro's [hpost] at [usegs]). *)
Definition hpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    : Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] (fun _ => [])
    (fun r _ _ a0 => a0 = gzw r).

(** fuzz_one after its operations: gzclose, remove, the mode cell's end, the result. *)
Definition epik (x : option G * bool) : M St Z :=
  let (file', stop) := x in
  gbind gops (gzclose gops gfuel file')
    (fun _ => gbind gops (remove_path gops hops GZIO_NAME)
                (fun _ => gbind gops (h_vla_close hops) (fun _ => gret gops (if stop then -1 else 0)))).

(** The world at the loop's points, at the mode cell's stack pointer (sp0 - 192). *)
Definition hworld (c : Cl) (s0st : St) (m00 : mem) (lo : Z) (sp0 tp : word) (rsav : list word)
    (s : St) (m : mem) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  env c s0st m00 [] sp0 tp lo /\ frame c s0st s m00 m sp0 []
  /\ env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ hcells m sp0 rsav
  /\ bytes_at usegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ client c s (wz (bv_unsigned sp0 + -192)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo /\ zlen rest < 2 ^ 31
  /\ lo + GZ_STACK + 131072 <= bv_unsigned sp0 /\ bv_unsigned sp0 mod 16 = 0 /\ bv_unsigned sp0 <= 2 ^ 47.

Local Notation Q ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo :=
  (hpost ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo).

(** The epilogue, from the loop's exit with the result in s4. *)
Definition epi_stmt : Prop :=
  forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (f : option G) (file dp : Z) (rest : list Z) (stop : bool)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m f file dp rest ->
  gz_room f 0 -> frm0 fc ->
  implM usegs (epik (f, stop)) s (Q ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v
             (wz (if stop then -1 else 0)) s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_exit) fc None m (seg_rom usegs)).

(** The lower room (GzH/HarnessDefs's text). *)
Definition gz_low (f : option G) (k : Z) : Prop :=
  forall g, f = Some g -> - POS_MAX + k <= Z.min 0 (x_pos (g_x g)).

Definition hroom (k : nat) (r : option G) : Prop := gz_room r (Z.of_nat k * 2 ^ 61) /\ gz_low r (Z.of_nat k * 2 ^ 61).

Definition croom (k : nat) (r : option G) : Prop :=
  gz_room r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) /\ gz_low r (Z.of_nat k * 2 ^ 61 + 1) /\ (k <= 1)%nat.

Lemma gz_low_mono : forall (f : option G) a b, b <= a -> gz_low f a -> gz_low f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Lemma croom_low : forall (k : nat) (f : option G), croom k f -> forall g, f = Some g -> - POS_MAX < x_pos (g_x g).
Proof.
  intros k f [_ [L _]] g Hg. specialize (L g Hg).
  assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]). lia.
Qed.

Lemma croom_of_hroom : forall (k : nat) (f : option G), hroom (S k) f -> (k <= 1)%nat -> croom k f.
Proof.
  intros k f [U L] Hk.
  assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
  split; [| split; [| exact Hk]]; intros g Hg; [specialize (U g Hg) | specialize (L g Hg)]; rewrite ?E61, ?E32 in *;
    lia.
Qed.

(** Where an operation of the [k]-th iteration leaves the machine: at the join (0x17358) with the loop's
    registers (s2 the input still to decode, s9 its length, s7 the table, s8 the iteration), or, for an
    operation that ends the call ([goto exit]), at the exit with -1 in s4. *)
Definition at_join (k : nat) (c : Cl) (s0st : St) (m00 : mem) (lo : Z) (sp0 gp tp : word) (rsav : list word)
    (dp' : Z) (rest' : list Z) (x : option G * bool) (s' : St) (ms' : machine_state) : Prop :=
  exists (file' : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6
          : word)
         (F : bvmap 5 word) (fc : bv 32) (m' : mem),
    hworld c s0st m00 lo sp0 tp rsav s' m' (fst x) file' dp' rest' /\ frm0 fc /\ hroom k (fst x)
    /\ if snd x
       then ms' = MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
                          s2v s3v (wz (-1)) s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                      F (wz loop_exit) fc None m' (seg_rom usegs)
       else ms' = MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
                          (wz dp') s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest')) s10v s11v
                          t3 t4 t5 t6)
                      F (wz loop_join) fc None m' (seg_rom usegs).

(** Case [cs] of the switch, from its target with the operation's byte [b] (b mod 26 = cs) consumed, to the
    join or the exit: an implM of run_op on the decoded operation. *)
Definition case_stmt (cs : Z) : Prop :=
  forall (k : nat) (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z) (sp0 gp tp : word) (rsav : list word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (k <= 1)%nat -> b mod 26 = cs ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  implM usegs (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_join k c s0st m00 lo sp0 gp tp rsav
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz (Z.of_nat k))
             (wz (zlen d')) s10v s11v t3 t4 t5 t6)
        F (wz (jt cs)) fc None m (seg_rom usegs)).

End Defs.
