(*         (Part D, ZD_P_SMALLS,           ): the P twin of                  (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER D. The state deflateInit2_ hands to deflateReset, as
   ZdInitRstP.srep_atI0 of a memory twin. The model runs under the statement's allocation oracle G0; the hooks give each
   grant's bytes only as `exists body`. The twin is the same construction (DeflInitLib.sIF) with every oracle the
   grant's own bytes ([bor body]), and its pending_out chosen so that pending_buf + pending_out is the grant's junk at
   offset 32 (deflateInit2_ never stores pending_out; deflateResetKeep overwrites it, so the twin after the reset is
   DeflInitLib.sLM over the same oracles, and DEQs with the G0 state is ZdDeqInitU.sLM_deqs).
   - [vals_I]: the 59 scalar values of the twin (_tr_init's six descriptor fields at the grant's bytes).
   - [init_scalarsI]: the scalars, from ZdInitRawP.di_ok: a stored field is its cell ([st_C8] / [st_C4] / [st_C1]),
     every other field is read inside one of di_ok's grant pieces ([jk_u8] .. [jk_u64]).
   - [init_arrays]: the inline arrays (trees, bl_count, heap, depth): grant pieces at 204 and 3008.
   - [blk_bytes_cells] / [blk_ush_cells]: window / prev / head / pending_buf from their grants' bytes.
   - [init_zsrep]: the z_stream new_stream left, as zsrep of zstrm0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdInitCellP ZdInitRstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the twin *)

Definition twinI (body bW bP bH bB : list byte) (b0 bw bp bh bb : N) (cs : cstrm) (wr wb9 ml lv st0 B : Z)
    : deflate_state :=
  set_pending_out (sIF (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    (init_u64 (bor body) 32 0 - B).

(** its scalars, in DSLayout's order (the six descriptor fields at the grant's bytes) *)
Definition vals_I (body : list byte) (pv wr wb9 ml lv st0 W P H B : Z) : list Z :=
  [pv; 42; B; Z.shiftl 1 (ml + 6) * 4; B + (init_u64 (bor body) 32 0 - B); init_u64 (bor body) 40 0;
   wr; 0; init_u64 (bor body) 64 0; wrap8 Z_DEFLATED; swrap32 (init_u32 (bor body) 76 0);
   Z.shiftl 1 wb9; wb9; Z.shiftl 1 wb9 - 1; W; init_u64 (bor body) 104 0; P; H; init_u32 (bor body) 128 0;
   Z.shiftl 1 (ml + 7); ml + 7; Z.shiftl 1 (ml + 7) - 1; (ml + 7 + 3 - 1) / 3;
   swrap64 (init_u64 (bor body) 152 0); init_u32 (bor body) 160 0; init_u32 (bor body) 164 0;
   swrap32 (init_u32 (bor body) 168 0); init_u32 (bor body) 172 0; init_u32 (bor body) 176 0;
   init_u32 (bor body) 180 0; init_u32 (bor body) 184 0; init_u32 (bor body) 188 0; init_u32 (bor body) 192 0;
   lv; st0; init_u32 (bor body) 204 0; swrap32 (init_u32 (bor body) 208 0);
   init_u64 (bor body) 2904 0; swrap32 (init_u32 (bor body) 2912 0); init_u64 (bor body) 2920 0;
   init_u64 (bor body) 2928 0; swrap32 (init_u32 (bor body) 2936 0); init_u64 (bor body) 2944 0;
   init_u64 (bor body) 2952 0; swrap32 (init_u32 (bor body) 2960 0); init_u64 (bor body) 2968 0;
   swrap32 (init_u32 (bor body) 5300 0); swrap32 (init_u32 (bor body) 5304 0);
   B + Z.shiftl 1 (ml + 6); Z.shiftl 1 (ml + 6); init_u32 (bor body) 5900 0; (Z.shiftl 1 (ml + 6) - 1) * 3;
   init_u64 (bor body) 5912 0; init_u64 (bor body) 5920 0; init_u32 (bor body) 5928 0; init_u32 (bor body) 5932 0;
   init_u16 (bor body) 5936 0; swrap32 (init_u32 (bor body) 5940 0); 0;
   init_u32 (bor body) 5960 0].   (* zlib 1.4: the 60th scalar, slid at 5960 (read in the grant piece at 5960) *)

Lemma vals_I_eq : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B S,
  TrInit6p.dvals6p (set_gzhead (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0) (DSLayout.DSP pv W P H B) S
    (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
     init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0)
  = vals_I body pv wr wb9 ml lv st0 W P H B.
Proof. intros. reflexivity. Qed.

(* ===================================================================== *)
(** ** cells of a cell list *)

Lemma swrap32_mod : forall x, x mod 2^32 = swrap32 x mod 2^32.
Proof.
  intros x. unfold swrap32, two31. rewrite wrap32_mod.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma swrap64_mod : forall x, x mod 2^64 = swrap64 x mod 2^64.
Proof.
  intros x. unfold swrap64, two63. rewrite wrap64_mod.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

(** a stored cell, as an E1 cell of any value equal to it modulo the width *)
Lemma st_C8 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + o) 8 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 8 x); [|change (8 * Z.of_nat 8) with 64; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le8_Z_to_bv. exact R.
Qed.

Lemma st_C4 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + o) 4 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 4 x); [|change (8 * Z.of_nat 4) with 32; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le4_Z_to_bv. exact R.
Qed.

Lemma st_C1 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C1 (Z_to_bv 8 x)) ->
  0 <= o -> x mod 256 = v mod 256 -> MemRel.cell psegs m (S + o) 1 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 1 x); [|change (2 ^ (8 * Z.of_nat 1)) with 256; exact E].
  apply CellBridge.cell_ov. exact R.
Qed.

(** a field read inside a grant piece [CB n (sl b o n)] of a cell list *)
Lemma jg_u64 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 8 (init_u64 (bor b) f 0)); [|change (8 * Z.of_nat 8) with 64; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u64 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u32 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 4 (init_u32 (bor b) f 0)); [|change (8 * Z.of_nat 4) with 32; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u32 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u16 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 2 (init_u16 (bor b) f 0)); [|change (8 * Z.of_nat 2) with 16; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u16 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u8 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 1 (init_u8 (bor b) f 0)); [|change (8 * Z.of_nat 1) with 8; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u8 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

(** the same inside the struct: closed piece bounds, the struct's own range *)
Lemma jk_u64 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u64; eauto. lia. Qed.

Lemma jk_u32 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u32; eauto. lia. Qed.

Lemma jk_u16 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u16; eauto. lia. Qed.

Lemma jk_u8 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u8; eauto. lia. Qed.

(** closed numeric side goals (nat literals of 5000 or more are Nat.of_num_uint terms: no lia) *)
Ltac zc := first [ (vm_compute; congruence) | lia ].
(* zlib 1.4 (                 ): `f_equal; assumption` closes the gzhead field's read inside the block (the 8 bytes
   at 56 are not stored at 1.4; init_scalarsI takes their value 0 as a premise) *)
Ltac modeq := first [ reflexivity | (f_equal; lia) | (f_equal; f_equal; lia) | apply swrap32_mod | apply swrap64_mod
                    | (f_equal; assumption) | (vm_compute; reflexivity) ].
Ltac lenb HL := rewrite HL; apply Nat.leb_le; reflexivity.

Ltac jp HC HL o n :=
  first
    [ eapply (jk_u64 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u32 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u16 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u8 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq] ].

(** one field of the struct deflateInit2_ hands over: a stored cell of di_ok, or a read inside one of its grant pieces *)
Ltac fld HC HL :=
  first
    [ eapply st_C8; [exact HC | reflexivity | zc | modeq]
    | eapply st_C4; [exact HC | reflexivity | zc | modeq]
    | eapply st_C1; [exact HC | reflexivity | zc | modeq]
    | jp HC HL 32%nat 16%nat | jp HC HL 56%nat 8%nat | jp HC HL 64%nat 8%nat | jp HC HL 73%nat 7%nat
    | jp HC HL 104%nat 8%nat
    | jp HC HL 128%nat 4%nat | jp HC HL 148%nat 48%nat | jp HC HL 204%nat 2804%nat | jp HC HL 3008%nat 2880%nat
    | jp HC HL 5900%nat 4%nat | jp HC HL 5908%nat 44%nat | jp HC HL 5960%nat 8%nat ].
(* zlib 1.4 (                 ): the piece list follows ZdInitRawP.di_x's 1.4 cut (the same as U's): the gzhead piece at 56 (not
   stored at 1.4) and 44 bytes at 5908 (bi_used at 5944 is inside them; high_water is at 5952) *)

(*               (G08 speed,     ; proof only, statements unchanged): fld tries up to 3 stored-cell lemmas and then
   12 pieces x 4 widths per field, each failed attempt computing cell_at over the cell list with its CB 2804 / CB 2880
   pieces (init_scalarsI's split: 32.8 s u at G08's zr18). fld2 reads the field's offset and width off the goal, finds its
   piece by one closed computation (pidx over the same piece table as fld) and applies the one lemma of that width;
   fld stays as the fallback. *)
Definition pieces_I : list (Z * Z) :=
  [(32, 16); (56, 8); (64, 8); (73, 7); (104, 8); (128, 4); (148, 48); (204, 2804); (3008, 2880); (5900, 4); (5908, 44);
   (5960, 8)].
Fixpoint pidx (ps : list (Z * Z)) (k f w : Z) : Z :=
  match ps with
  | [] => -1
  | (o, n) :: r => if ((o <=? f) && (f + w <=? o + n))%bool then k else pidx r (k + 1) f w
  end.
Ltac jpw HC HL o n w :=
  lazymatch w with
  | 8%nat => eapply (jk_u64 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
  | 4%nat => eapply (jk_u32 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
  | 2%nat => eapply (jk_u16 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
  | 1%nat => eapply (jk_u8 _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
  end.
Ltac stw HC w :=
  lazymatch w with
  | 8%nat => eapply st_C8; [exact HC | reflexivity | zc | modeq]
  | 4%nat => eapply st_C4; [exact HC | reflexivity | zc | modeq]
  | 1%nat => eapply st_C1; [exact HC | reflexivity | zc | modeq]
  end.
Ltac fld2 HC HL :=
  lazymatch goal with
  | |- MemRel.cell _ _ (_ + ?f) ?w _ =>
      let k := eval vm_compute in (pidx pieces_I 0 f (Z.of_nat w)) in
      lazymatch k with
      | 0 => jpw HC HL 32%nat 16%nat w | 1 => jpw HC HL 56%nat 8%nat w | 2 => jpw HC HL 64%nat 8%nat w
      | 3 => jpw HC HL 73%nat 7%nat w | 4 => jpw HC HL 104%nat 8%nat w | 5 => jpw HC HL 128%nat 4%nat w
      | 6 => jpw HC HL 148%nat 48%nat w | 7 => jpw HC HL 204%nat 2804%nat w | 8 => jpw HC HL 3008%nat 2880%nat w
      | 9 => jpw HC HL 5900%nat 4%nat w | 10 => jpw HC HL 5908%nat 44%nat w | 11 => jpw HC HL 5960%nat 8%nat w
      | -1 => stw HC w
      end
  end.

(* ===================================================================== *)
(** ** the scalars *)

Lemma init_scalarsI : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE): gzhead is not stored; the zeroed block has 0 there *)
  ds6u_scalarsI m S (DSLayout.DSP pv W P H B) (set_gzhead (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0).
Proof.
  intros m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL S0 SH HZ56.
  exists (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
          init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0).
  rewrite vals_I_eq. unfold vals_I, DSLayout.dsl_layout, DPImg.psegs. cbn [MemRel.fields].
  repeat match goal with |- _ /\ _ => split end.
  (*                the 61 goals in short sentences (each field's `reflexivity` walks the cell list by conversion, so the
     fields behind the big pieces, offsets 2904 .. 5960, cost about 0.3 s each: three per sentence) *)
  1-10: first [exact I | fld2 HC HL | fld HC HL].
  1-10: first [exact I | fld2 HC HL | fld HC HL].
  1-10: first [exact I | fld2 HC HL | fld HC HL].
  1-10: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  1-3: first [exact I | fld2 HC HL | fld HC HL].
  all: first [exact I | fld2 HC HL | fld HC HL].
Qed.

(* ===================================================================== *)
(** ** the inline arrays *)

Lemma jg_arr16 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 2 cnt (arr_get (arr_u16_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u16_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u16; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma jg_arrs32 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 4 cnt (arr_get (arr_s32_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_s32_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u32; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | apply swrap32_mod].
Qed.

Lemma jg_arr8 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 1 cnt (arr_get (arr_u8_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u8_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u8; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma init_arrays : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  DS6p.ds6p_arrays m S (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B).
Proof.
  intros m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL S0 SH.
  unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays, DPImg.psegs.
  repeat match goal with |- _ /\ _ => split end.
  all: first
    [ eapply (jg_arr16 _ _ _ 204 2804); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia]
    | eapply (jg_arrs32 _ _ _ 3008 2880); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia]
    | eapply (jg_arr8 _ _ _ 3008 2880); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia] ].
Qed.

(* ===================================================================== *)
(** ** window / prev / head / pending_buf from their grants' bytes *)

Lemma whole_sl : forall (m : mem) A b (k : nat), rw_cells psegs m A [CB k b] -> length b = k ->
  rw_cells psegs m A [CB k (sl b 0 k)].
Proof.
  intros m A b k H L. unfold sl. change (skipn 0 b) with b.
  replace (firstn k b) with b; [exact H|]. symmetry. apply firstn_all2. rewrite L. apply le_n.
Qed.

Lemma blk_bytes_cells : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = n -> 0 <= A -> A + n <= 2^64 ->
  MemRel.cells psegs m A 1 1 (arr_len (blk_bytes (bor b) n)) (arr_get (blk_bytes (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_bytes. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_sl m A b k H L) as H'. rewrite Z.mul_1_l.
  eapply (jg_u8 m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  unfold init_u8. rewrite Z.add_0_r, Z.add_0_l. reflexivity.
Qed.

Lemma blk_ush_cells : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = 2 * n -> 0 <= A -> A + 2 * n <= 2^64 ->
  MemRel.cells psegs m A 2 2 (arr_len (blk_ush (bor b) n)) (arr_get (blk_ush (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_ush. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_sl m A b k H L) as H'.
  eapply (jg_u16 m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  f_equal. unfold init_u16. replace (2 * i + 2 * 0) with (0 + 2 * i) by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the z_stream new_stream left (ZdInitRawP.zs_st after deflateInit2_'s state store) *)

Lemma cell_rw8 : forall (m : mem) a v, MemRel.cell psegs m a 8 v -> wr_at psegs m a 8 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m a v C); lia | exact W].
Qed.

Lemma cell_rw4 : forall (m : mem) a v, MemRel.cell psegs m a 4 v -> wr_at psegs m a 4 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); lia | exact W].
Qed.

Definition zeros112 : list byte := repeat (Z_to_bv 8 0) 112.

Ltac zf HZ WZ :=
  first
    [ apply cell_rw8;
      [ first [ eapply st_C8; [exact HZ | reflexivity | zc | modeq]
              | eapply (jg_u64 _ _ _ 0 48 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq]
              | eapply (jg_u64 _ _ _ 88 24 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq] ]
      | eapply wr_at_sub; [exact WZ | lia | lia | lia] ]
    | apply cell_rw4;
      [ first [ eapply st_C4; [exact HZ | reflexivity | zc | modeq]
              | eapply (jg_u32 _ _ _ 0 48 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq]
              | eapply (jg_u32 _ _ _ 88 24 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq] ]
      | eapply wr_at_sub; [exact WZ | lia | lia | lia] ] ].

Lemma init_zsrep : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawP.zs_st S) ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> zsrep m pv S zstrm0.
Proof.
  intros m pv S HZ P0 P8 PH.
  pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (ZdInitRawP.zs_st S))) with 112 in WZ.
  unfold zsrep, zsrep_hz.
  split; [zf HZ WZ|]. split; [zf HZ WZ|]. split; [zf HZ WZ|]. split; [zf HZ WZ|].
  split; [zf HZ WZ|]. split; [zf HZ WZ|]. split; [zf HZ WZ|]. split; [zf HZ WZ|].
  split; [exists 0; split; [reflexivity | zf HZ WZ]|].
  split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
          split; [zf HZ WZ|]; split; [zf HZ WZ|]; split; [zf HZ WZ|]; split; [zf HZ WZ | zf HZ WZ]|].
  cbn [zs_total_in zs_total_out zs_adler zs_data_type zstrm0]. repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** the twin's model invariants, and srep_atI0 *)

Lemma init_srepI0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegs m pv (ZdInitRawP.zs_st S) ->
  rw_cells psegs m S (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE, as init_scalarsI): gzhead is not stored *)
  rw_cells psegs m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegs m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  ((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + 5968 <= 2^47 ->
  ((0 < W /\ W + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= W) -> W + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < P /\ P + 2 * Z.shiftl 1 wb9 <= AddrP.img_lo) \/ AddrP.img_hi <= P) -> P + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < H /\ H + 2 * Z.shiftl 1 (ml + 7) <= AddrP.img_lo) \/ AddrP.img_hi <= H) -> H + 2 * Z.shiftl 1 (ml + 7) <= 2^47 ->
  ((0 < B /\ B + Z.shiftl 1 (ml + 6) * 4 <= AddrP.img_lo) \/ AddrP.img_hi <= B) -> B + Z.shiftl 1 (ml + 6) * 4 <= 2^47 ->
  P mod 2 = 0 -> H mod 2 = 0 ->
  let D := twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  dsk_blocks L D S (DSLayout.DSP pv W P H B) -> dsk_apart pv S (DSLayout.DSP pv W P H B) D ->
  srep_atI0 m L HA pv zstrm0 D S (DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ HC HL HZ56
    HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 IS SU IW WU IP PU IH HU IB BU P2 H2 D BLK APt.
  assert (I0 : 0 < AddrP.img_hi) by (vm_compute; reflexivity).
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  unfold srep_atI0, dsk_wr, dsk_invI, dsk_bytes, dsizesUI, DS6p.ds6p_windowA, DS6p.ds6p_prevA, DS6p.ds6p_headA,
    DS6p.ds6p_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  split; [exact (init_zsrep m pv S HZ P0 P8 PH)|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold gzh_addr; reflexivity|].
  split; [exact (init_scalarsI m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia) HZ56)|].
  split; [exact (init_arrays m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold dsk_rangesI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_window].
    eapply blk_bytes_cells; [exact HW | exact LW | exact EW | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_prev].
    eapply blk_ush_cells; [exact HP | exact LP | exact EP | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_head].
    eapply blk_ush_cells; [exact HH | exact LH | exact EH | lia | lia]. }
  split.
  { unfold DPImg.psegs. cbn [DSLayout.p_pending_buf].
    eapply blk_bytes_cells; [exact HB | exact LB | exact EB | lia | lia]. }
  split; [exact BLK|].
  split.
  { cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf DSLayout.p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (ZdInitRawP.di_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    (* r15: the z_stream's 112 bytes, from the stream's cells (all 112 bytes) *)
    pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (ZdInitRawP.zs_st S))) with 112 in WZ.
    unfold DS6p.ds6p_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. unfold DS6p.ds6p_SIZE.
    repeat split; lia. }
Qed.
