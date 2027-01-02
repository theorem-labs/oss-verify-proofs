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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepP () := KReplay.lz_vm "##]UI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DP5DPImg5psegsC;!ssb2Zd:ZdInitRawP5zs_stC56Stdlib6ZArith6BinInt1Z2lt!ww>Z01!w,25Logic2eq00!sz<6modulo!s~@2!t`>e!sB<3add!sC=pow!t|83and!x^b5Cells8!x\$_at!sr`3Mem5wr_a!w\=6of_n!t5b!u%%:!u%%size!zdeZRepP5zsrep!ss\8ZlibSpec6zmodel6ZIface6zstrm!#3C,!x-31!~sG1K!~s;4list02I!vpe4cell00K!spk1C!#6R?7Z_to_bv!uPB1!wWs;zs_total_in!t&s<!t&+out!vgl2!tuwdata_type!t's8zs_adler!#6_9x00!}glmsgP!}gv_msgK!#<tB1!#7V<opp!#;3nepP8cell_rw8!s~r5st_C8K!#;Q:1!#?r;:comparison00K!sLG2!sLH3C!tZ76eq_ind!yh85False!#AK-!sC-4True0!#6|8!sB%1!t?89!s{$_ind!w7g8ZdFrameP9wr_at_sub!yS<>pow_pos_nonneg!sN<:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!ub$!vu4!#7E20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!yT5!u@-uni!t\?4ki!#=>$!tXK!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF!#>|=!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#3;=!sF%1!t@A=!t@0C!y}<4find!zb@1!#6Qq6jg_u64!uU<3nat!wX>!sE$2!#95rzeros112!#?zk5K!#S7C!#D-AD!#D-%_obligation_1!#J7e7cell_at!vag;!va%CellP2slI!w{@!#PF+5Arith8PeanoNat3Nat3leb!#:@2!sF$2le!s`A6leb_le!#:E1!sz$addC!ta;6length!#6aE8!#49H5!#AHC2!#48D7!#>CG1!#Aty4!~Iw32!#Au9x!#8VF6!#4J?3!waI1".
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
  ltac2:(KReplay.run1z (kr_t_ZdInitRepP ()) [] "#%8Xp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1pB1000g002]S1>Q1>g003;S1?g004FS1@f2f1g005SS1Af0O1O4g006hS1Bg007DS1Cf2O2g007bS1D!sg%8<S1Ef3g008\S1F!tA&GO2Q1CO3g009:S1Hg009VS1If4g00:3S1JQ1F!uV$!uN&KQ1GO2S1LO2Q1JQ1K!sF$!uP$MO2S1NO2f3Q1?Q1@f6f5Q1Af4!to&:PS1Og00:kS1PQ1@f7f6Q1Af5!sF&<7S1Q!s>&g00=>S1Rg00=^S1S!sN'1!sR&>lS1Tf8!sQ&@9S1UO4f0Q!t#%9f8Q1Af7O1O4Q!sz%:f9Q1RQ!sp%8!sp-APS1V!u#&;Q1If:!uh'!xC&AkS1WQ1W!uy+X!sd%S1YO1S1ZO2S1[g00BPS1\g00C0S1]g00D:S1^g00EDS1_Q19f9O2O1S1`g00EjS1aQ1]O1O3O4Q1O!tO2!vi$bQ1\Q1]Q1^Q!sg$!tf-W!s+'!s//!s2%!tc$c!uW&!s$2S1d!tR%eQ!tM-S1f!tP5!uy,!t#$4!sk/gO2S1h!tl=2!tu1!s5/Y!tg9O1S1i!ti%j!ti1k!tiA!t3+!wb&l!st'm!s,%nO2S1o!ty4CO2S1pO1S1q!t=,S1rO4S1s!t@8!}|$tO2S1u!st2g00FJS1vQ1UO1O2O1!u71w!su8mO1S1xO2S1y!su5GfS1z!su:{!wqDl!vs/|O2S1}!t1%g00ICS1~!t6+JMS20!t6921!w>D2!{z-22!s,%3O1S2!yB$S25O2S26!uT5KjS27!tD:8Q1Og00MCS29Q1>!s%$OQ1DQ1;Q1>O1g00M]g00Nj!sg%1S2:g00PAS2;Q1>f0O2O!#4+&<Q1If;Q1FQ24O1S2<O2!t[2!sU$!tP0O2i202mapB0120S2=O2S2!tR$29Q1:Q1:!s/H!vY+@Q1If?!z-$!tJ+f4!tB1!sT5G!sT,~f3!sT/S2?!sW7FQ!w@%@!t5/!uQ0S2A!s_917O1S2B!t@/1!s_1CO4!s\5!xq-!xj%!z/&2D!tQ/0!sp1EO4O2!s$%i212rs!w,$1O2i222ao!s4$!sB$32n!s4%3O2i242ai!s4$!we$52n!s4%5S2FO2S2G!uM$OQ1HQ1CQ!}>+Q1B!s3'Q1NO2O2!sN1z!sN/z!sN<!zi+Q1B!s3'!sN3g00Pc!#;T,!#72$X!v/%HO1S2IO2S2JO1S2KQ!}%+!sx$!s3%Q2J!sx+BQ1Cf:O2S2L!{c'>Q1Ef:Q!#=D'S2M!tm$!}M$LO2!t_$S2!s'$OO2S2P!w-'S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2g00Q@S2Zf;Q1[f9g00RXS2[f;f:Q1Af9O1Q1Zf9f9f8g00SmS2\!}O$]O1Q2;!xb$`!u=%Dg00TGS2]g00TmS2^g00USS2_O3S2`f0Q2`g00V9S2aQ2]Q2^!s+$]p-0f0g00VUS2bg00W2S2cQ2bi261cn0112600030!s#$i271e!xx$7g00WNS2dQ2_f0O6Q!sc%jQ2bf0O2S2ei281HpB2128i293Heq!s3$9i2:1x!sj$:S2f!y1'ZO2dQ2\!w>&9!x]&O:g00XIS2g!v/%FQ1cO1S2hQ1[Q1G!u/$Y`S2iQ!#A[&2j!x<%Q1KO2S2k!t-'!sB$l!sB'LO2!#Cw$!s+%S2m!sN'!s\$nQ2cg00ZHS2o!t$%f1O3pB!uy%;2H!#4[$;S2pQ!sS$!sd'!s~/!sF$qQ!tj&MO2S2rQ!t_,!s7$s!t_'!y]$t!tb1u!t&&!tR&M!tR,!tL'v!tL1N!tL3wg00Zlf>!uu&x!sO%f>O2Q2l!s\'Ef@!sF&y!v43z!wU$ag00[]S2{O1g00\IS2|Q!s3'iS2}Q1>f1O2S2~g00]GS30!#9-&]eS31g00^IS32!s;'_4S33g00_SS34Q34g00`3S35g00`SS36!#Ga$a>S37!tM$3O2S38g00aaS39g00bHS3:Q1>Q!s<$bkS3;!sO$ZO2O3S3<O4g00cNS3=O7g00cnQ!tK&Q35O2S3>g00dPf0f2Q2\g00eBS3?g00ebS3@O2S3AQ1DQ!s9$fBf0f2O2Q3@O3dg00fn!t9$Cf!#<'$3Bi2<4__ff!{B$<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!x0$?!sr$Hf0Q1If0!u7$S3C!wK$12?f0f@O1i2@7__arith!sh$@i2A6__sat9!s6$Ai2B7!s6$10!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&3!s7$EQ2jQ2mQ2pQ2qQ2rQ2uQ2vQ2wQ2xQ!xs'!xa$Q!xi&Q2~Q!xU&Q31!v~,3Q!xA$Q35Q!x7$Q!wo&<Q!wj&GO2S3DO3Q39!sB'8!sB&2h!x-%EO4Q3=O7Q3>Q3B!vv%!vj%!va%!vY/Q1IQ3!~<%!vb%2hO2S3F!vb1!vW%!vM%!vB%!v7%!v+%!uy&!uX2g00gMS3G!uO&!ubH!uY%CO2S3H!uW$D!uA&S3I!uD;Q2lf!x#%@S3JO9O5Q1VQ1fQ2YQ!#8d$bQ1dQ!#8`1MQ1dQ1df8Q!#8]4eO2O2Q2fQ2s!#6P+!sV$!#6Q%Q!#6L%2h!t'$Gf0!xn~8!xX61M!xX%K!xXN!|3+MO2S3L!xOV!{J~!{J$KQ!{?+!{%TL!{%%!zwX!yL-kQ2X!yL&hQ1i!yL3gQ1iQ1i!yL8j!yL'!#8d%g!#<~-!s^$!yT6h!yT~!yT=g!yT%M!yTWgO2S3N!yT~!yT[M!yT^N!yTisQ2W!yT&oQ1C!yT3n!y-$C!yT8qO2O2S3O!yW-n!yW1!#@,$O2S3P!yZ1o!yZ~!yZ=n!yZ%Q!yZWnO2S3R!yZ~!yZ[Q!yZ^R!yZiwQ2V!yZ&u!#Oq&g00gkS3S!yd-g00iAS3Tg00i`S3UQ!s%~!s%VTO1!s$QS3V!sKE!s$1S3Wg00j?S3XQ1t!vJ'!|l6g00kWS3YQ3WQ1\Q1=g00laQ1<Q1Cg00mD!s1%!{7%Z!sI%Q!s/~!s/~!s/~!s/~!s/YaQ1=O1O3!s$QS3[!sKE!s$22!#Uv%!ym'g00n7S3\!#8$&3TO2!#7o%!y|$g00oBS3]Q3XQ3TQ3W!sj&3dS3^g010US3_Q3_!#Xx%3?g0114S3`f1f0!#MB%g011TS3af2f1!#Pd&S3bQ3a!sK&!s_$Q3`!sG%!sZ$S3c!sO%Q3cQ3af3f2!sa'g011n!s`%f1n2001!#W6$120!#W?&F1mpB012Fi2G1n!s1$GS3dQ!ty%3bpB112F!s+$GS3ef0g012QS3f!uZ&2g012h!wd$XO2S3gQ3AO!#M6$8S3h!#:x&R!~|$Q1tO2d!s:'I!}w$!#KJ$!sH,RQ3WO1O2S3i!sR$!#8K\g013HS3j!#8P8!#8g?Hg013lS3kQ38!#KS'lg014SS3mQ34!#9QC!#L8$!sc,nO8!#9KEBQ1Cf0O2S3o!#Vs%!v$$p!#WF,?f0f@f=O2S3q!#9]FS3r!#<0`!v^W!#Vf'155S3s!s4$!#?$$KO2S3tQ1<O3!#<b%!sD%tQ19O3S3u!vP+vQ!w0I:!t@/Q3HO3S3w!#R{&<O2S3x!t8&!t&'!wQHH!#@E%!#c:'3y!zt'If1!#jF$!#ko$!#\-0!wf%;O2S3z!wfI{!#Cv,!#g+/O@!#Cx-u!#Cx~!#Cx;t!#;g$|!#CxVtO2S3}!#Cx~!#CxY|!#Cx]}!#Cxh{Q2U!#Cx%y!#lC'!#Cs/!#6_$Q3XQ1x!sH'f8Q3^Q!#6U4xO2dQ1DQ2]g015XS3~Q2_O3S40f0Q40Q!#i2$3~!#i2,Q2cQ2bQ2b!#h{2!uh$7Q!#hq-Q2e!u8$8!s+$9!sH$:S41!{w'x!v2&iO2dQ3rQ!{90z!{9=y!{9~!{9=x!{9$42!{9WxO2S43!{9~!{9Z42!{9]43!{9h21Q2Tg016>S44f;Q1}!#s9&g017VS45!{C0U!s%~!s%?W!#K&D!s$QS46Q3V!}^$|!uh'!#UD63Y!sM$[!#E/3Q!#E&+46!#E&/VQ!#D}$!t0$!#D}+47Q3dQ3ef0Q3f!sC&2Q!#BY048Q!}V&RQ46O1S49Q1|!#B\0|Q1FQ14O1S4:!#Bd$49Q1RQ3VO1O2S4;!~,&!#>}v!#=tY!}x%|!}x%!#j=&2@O2S4=!#=|U!#=j1|O2!ss$!#=j3Q!#=bI4>!#5O+!#{v&!#|[$2BO2S4?!#5Z4}Q4:!#5Z~!#5Z$4<!#5DV|O2S4@!#5D~!#5DY!xh'4:O2S4A!#5OZ@!sg$Q!#o_fQ!#oZPH!w[$A!u#B!#aK%4:O2!#oT'4B!#6o'8Q2S!#?&$26!$'w'!#?&0!#4J'25!sH'f8Q47Q48!~g&49Q25!~v025!#8^$!~^+!{<07!#=e;26!#=e~!#=e:25!~k%C!{GV25O2S4D!{G~!{G[C!#=e]D!#=eh>Q2Rg018lS4E!w/$=Q1CQ1V!$:B,Q2:Q2!#we+4F!$:0'!$<7%2<O2S4GQ1rO4!#;X&>O1Q4FO2!zx%4G!#jR42<!#jR'!#j:-2<!zN$!#j#04G!z3~!z37xO3S4H!z'W!v&$I!z'~!z'[H!z'^I!z'dO4O4!z/$GQ2QQ4EQ1:Q2FQ1p!s2&!$?fI?Q1If!zG%!z,%!s@4GO2Q!$?;0!s@&2@O2Q!$>t0!s@'BO2Q!$>U,!s='DO2Q!$=z-!v5$1!s-&!s6'3!s-&4!uBB!tC+>Q1If=!u97!s@'!$Ae-Q1p!$?Z/4J!sX6!uQ6!s@'!uQ2!s='!uQI!uI9!t2+=Q1If<!u@7!s@'GO2Q!u$1!s@&!#B^$!sZ7!u$3!s='!u$A!tx0!sy+!$GX&!to5!s@'!to5!s@&!to6!s@'B!sZ+!s=0!to9Q1pQ!$T=3CO2S4K!t,2!sC'GO2S4L!t0$S4M!sF4!#G,$N!sc$S4O!sF5BO2S4P!sf&Q!sC2DO2S4R!sc&SO2S4TO2S4U!#7O'KQ1C!#WH;!#7U&^Q3h!#K?+!#WC$C!#K<0C!#V'43P!#?//4K!#7z~!#7z+w!#G:V!wh$V!#7l~!#7lX3w!#7l]V!#>qg4MQ4UQ44f;Q4LQ1CQ!#UI1!yD+G!yD/!#]a1G!yD1G!#Hq%!#\I7CQ!#Mh$S4W!yW1L!#Mk~!#Mk'!#>S+DO3S4X!yeW!~2$Y!#>S~!#>SYXQ!#Mn\Y!#Mn]!#LN+4OQ4T!#4'%N!#4'=2@!ye=2@!#LI0@!#4'DN!#E#~!#E#44=O3S4Z!#E#V@O2S4[!yR~!yR[Z!#49][!#49hQQ4S!#49%P!#49=2B!yR>B!yR1B!#494!#3~2P!#3~~!#3~5!#R`$B!#R`$\!yZWBO2S4]!yZ~!yZ[\!#4-]]!#4-d!#3}$R!#3}4!#YH+D!yQ%!#YC2DO2d!#A9&I!sL$!#YC2!#3x2R!#Y-~!#Y-;D!yL%^!yLWDO2S4_!yL~!yL[^!#4$]_!#R%g!s$1Q1VQ1!$e_'CO2S4`Q2tO2S4aQ1OQ!s+/!sN%2K!sN&b!$];%2JO2S4cO2S4dQ2PO2S4eO2S4fO2Q1VQ!sv$!#blf3!#W{BQ4`!#bd&Q2\!$cS$O2S4gO4S4h!tZ$aQ4fQ!s2,e!s2'dQ2P!s/$bQ4c!$`&%2IO2!$`#+!s4$4c!$^G-!$_n/2I!$_n2!$_k/2J!w{$!$_k'!v/`g019F!v7$!$,r'1Q2HO1O3O2!vIJb!vI'i2H!$\#$!s6%Hi2I!s6%!yo%IQ4g!y=%2LQ2O!|/a!#pz9l!#pz+l!#o|Go!$3P%1!vs0?Q!$38H!uC$MQ2N!uCF!uF4g019iQ1>Q!$cg$2O2f!x'+O4!uaD!$7SW!xA$!$c|$!$|M%2S4i!xQ+!vZ'!t&:I!sH,nO8O8!sWD!#7Q@g01:G!yx,S4j!swaHQ3kQ!uD54jO8!t|%!x|?i2J4__x!#WX$J!wx&3p!$i='!$>i+!}i&1DQ1>!$55$3!y[&3!#{3%>f3!s=$!sV/!yt/!s+$Jf0f@Q2yf1f<f=O5!z-H!|Bw!#z>,v!#y@Nf1!$8A+!#y8U!#92/2Qe!#9H4O4Q1Tf;!%1\$UO4ei2K2WZ!tX$Ki2L2_H!s2$L!$C>$!$C</!s/&!t9$8i2M2P!sR%Mi2N2P8!s2$Ni2O2P!#6b$Oi2P2H!t&%Pi2Q1S!s1$Qi2R2pv!s2$R!s+$Fo").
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
