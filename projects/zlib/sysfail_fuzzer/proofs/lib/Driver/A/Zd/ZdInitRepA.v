(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a DS6a TrInitApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdInitRstA A_diStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitCellU ZdInitRepU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation bor := ZdInitCellU.bor.

 
 

 
Lemma cell_modA : forall (m : mem) a w v v',
  MemRel.cell psegsAS m a w v -> v mod 2^(8 * Z.of_nat w) = v' mod 2^(8 * Z.of_nat w) -> MemRel.cell psegsAS m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *.
  rewrite <- (Z_to_le_bytes_mod w v' (8 * Z.of_nat w)) by lia. rewrite <- E.
  rewrite (Z_to_le_bytes_mod w v (8 * Z.of_nat w)) by lia. exact C.
Qed.

 
Lemma st_C8A : forall (m : mem) S cs o x v, rw_cells psegsAS m S cs -> cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^64 = v mod 2^64 -> MemRel.cell psegsAS m (S + o) 8 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegsAS m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 8 x); [|change (8 * Z.of_nat 8) with 64; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le8_Z_to_bv. exact R.
Qed.

Lemma st_C4A : forall (m : mem) S cs o x v, rw_cells psegsAS m S cs -> cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^32 = v mod 2^32 -> MemRel.cell psegsAS m (S + o) 4 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegsAS m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 4 x); [|change (8 * Z.of_nat 4) with 32; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le4_Z_to_bv. exact R.
Qed.

Lemma st_C1A : forall (m : mem) S cs o x v, rw_cells psegsAS m S cs -> cell_at cs (Z.to_nat o) = Some (C1 (Z_to_bv 8 x)) ->
  0 <= o -> x mod 256 = v mod 256 -> MemRel.cell psegsAS m (S + o) 1 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegsAS m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 1 x); [|change (2 ^ (8 * Z.of_nat 1)) with 256; exact E].
  apply CellBridge.cell_ov. exact R.
Qed.

 
Lemma jg_u64A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegsAS m (S + f) 8 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 8 (init_u64 (bor b) f 0)); [|change (8 * Z.of_nat 8) with 64; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u64 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u32A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegsAS m (S + f) 4 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 4 (init_u32 (bor b) f 0)); [|change (8 * Z.of_nat 4) with 32; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u32 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u16A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegsAS m (S + f) 2 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 2 (init_u16 (bor b) f 0)); [|change (8 * Z.of_nat 2) with 16; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u16 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u8A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegsAS m (S + f) 1 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 1 (init_u8 (bor b) f 0)); [|change (8 * Z.of_nat 1) with 8; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u8 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

 
Lemma jk_u64A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegsAS m (S + f) 8 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u64A; eauto. lia. Qed.

Lemma jk_u32A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegsAS m (S + f) 4 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u32A; eauto. lia. Qed.

Lemma jk_u16A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegsAS m (S + f) 2 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u16A; eauto. lia. Qed.

Lemma jk_u8A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegsAS m (S + f) 1 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u8A; eauto. lia. Qed.

 
Ltac zc := first [ (vm_compute; congruence) | lia ].
Ltac modeq := first [ reflexivity | (f_equal; lia) | (f_equal; f_equal; lia) | apply ZdInitRepU.swrap32_mod
                    | apply ZdInitRepU.swrap64_mod | (vm_compute; reflexivity) ].
Ltac lenb HL := rewrite HL; apply Nat.leb_le; reflexivity.

Ltac jp HC HL o n :=
  first
    [ eapply (jk_u64A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u32A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u16A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u8A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq] ].

 
Ltac fld HC HL :=
  first
    [ eapply st_C8A; [exact HC | reflexivity | zc | modeq]
    | eapply st_C4A; [exact HC | reflexivity | zc | modeq]
    | eapply st_C1A; [exact HC | reflexivity | zc | modeq]
    | jp HC HL 32%nat 16%nat | jp HC HL 64%nat 8%nat | jp HC HL 73%nat 7%nat | jp HC HL 104%nat 8%nat
    | jp HC HL 128%nat 4%nat | jp HC HL 148%nat 48%nat | jp HC HL 204%nat 2804%nat | jp HC HL 3008%nat 2880%nat
    | jp HC HL 5900%nat 4%nat | jp HC HL 5908%nat 44%nat | jp HC HL 5960%nat 8%nat ].

 
 

Lemma vals_IA : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B S,
  TrInitApi6a.dvals6a (set_gzhead (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0)
    (DSP pv W P H B) S
    (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
     init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0)
  = ZdInitRepU.vals_I body pv wr wb9 ml lv st0 W P H B.
Proof. intros. reflexivity. Qed.

Lemma init_scalarsIA : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegsAS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.ds6a_scalarsI m S (DSP pv W P H B)
    (set_gzhead (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0).
Proof.
  intros m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL S0 SH.
  exists (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
          init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0).
  rewrite vals_IA. unfold ZdInitRepU.vals_I, dsl_layout. change Segs6a.s6a_segs with psegsAS. cbn [MemRel.fields].
  repeat match goal with |- _ /\ _ => split end.
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 32%nat 16%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 32%nat 16%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 64%nat 8%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C1A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 73%nat 7%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 104%nat 8%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 128%nat 4%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 148%nat 48%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 204%nat 2804%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 3008%nat 2880%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 3008%nat 2880%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5900%nat 4%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C4A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5908%nat 44%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (eapply st_C8A; [exact HC | reflexivity | zc | modeq]) | first [exact I | fld HC HL] ].
  only 1: first [ (jp HC HL 5960%nat 8%nat) | first [exact I | fld HC HL] ].
  only 1: first [ (exact I) | first [exact I | fld HC HL] ].
Qed.

 
 

Lemma jg_arr16A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegsAS m (S + off) stride 2 cnt (arr_get (arr_u16_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u16_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u16A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma jg_arrs32A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegsAS m (S + off) stride 4 cnt (arr_get (arr_s32_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_s32_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u32A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | apply ZdInitRepU.swrap32_mod].
Qed.

Lemma jg_arr8A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegsAS m S cs -> cell_at cs o = Some (CB n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegsAS m (S + off) stride 1 cnt (arr_get (arr_u8_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u8_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u8A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma init_arraysA : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegsAS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  DS6a.ds6a_arrays m S (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B).
Proof.
  intros m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL S0 SH.
  unfold DS6a.ds6a_arrays, dsl_arrays. change Segs6a.s6a_segs with psegsAS.
  repeat match goal with |- _ /\ _ => split end.
  all: first
    [ eapply (jg_arr16A _ _ _ 204 2804); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia]
    | eapply (jg_arrs32A _ _ _ 3008 2880); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia]
    | eapply (jg_arr8A _ _ _ 3008 2880); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia] ].
Qed.

 
 

Lemma whole_slA : forall (m : mem) A b (k : nat), rw_cells psegsAS m A [CB k b] -> length b = k ->
  rw_cells psegsAS m A [CB k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl b 0 k)].
Proof.
  intros m A b k H L. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.sl. change (skipn 0 b) with b.
  replace (firstn k b) with b; [exact H|]. symmetry. apply firstn_all2. rewrite L. apply le_n.
Qed.

Lemma blk_bytes_cellsA : forall (m : mem) A b (k : nat) n,
  rw_cells psegsAS m A [CB k b] -> length b = k -> Z.of_nat k = n -> 0 <= A -> A + n <= 2^64 ->
  MemRel.cells psegsAS m A 1 1 (arr_len (blk_bytes (bor b) n)) (arr_get (blk_bytes (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_bytes. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_slA m A b k H L) as H'. rewrite Z.mul_1_l.
  eapply (jg_u8A m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  unfold init_u8. rewrite Z.add_0_r, Z.add_0_l. reflexivity.
Qed.

Lemma blk_ush_cellsA : forall (m : mem) A b (k : nat) n,
  rw_cells psegsAS m A [CB k b] -> length b = k -> Z.of_nat k = 2 * n -> 0 <= A -> A + 2 * n <= 2^64 ->
  MemRel.cells psegsAS m A 2 2 (arr_len (blk_ush (bor b) n)) (arr_get (blk_ush (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_ush. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_slA m A b k H L) as H'.
  eapply (jg_u16A m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  f_equal. unfold init_u16. replace (2 * i + 2 * 0) with (0 + 2 * i) by lia. reflexivity.
Qed.

 
 

Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Lemma unglueA : forall (m : mem) A c cs, rw_cells psegsAS m A (c :: cs) ->
  rw_cells psegsAS m A [c] /\ rw_cells psegsAS m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply (proj1 (rw_cells_app psegsAS m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma init_zsrepA : forall (m : mem) za zf pv S,
  rw_cells psegsAS m pv [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegsAS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm 0 S za zf 0) ->
  rw_cells psegsAS m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.zmsg_defA za zf m pv S zstrm0 /\ wr_at psegsAS m pv 112.
Proof.
  intros m za zf pv S H0 H48 H88 P0 P8 PH.
  assert (H0' : rw_cells psegsAS m pv [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                                     C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                                     CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H0| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  assert (H88' : rw_cells psegsAS m (pv + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0);
                                             C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H88| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  pose proof H0 as (_ & W0). pose proof H48 as (_ & W48). pose proof H88 as (_ & W88).
  cbn [cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm Nat.add] in W0, W48, W88.
  apply unglueA in H0'. destruct H0' as [X0 H0']. apply unglueA in H0'. destruct H0' as [X8 H0'].
  apply unglueA in H0'. destruct H0' as [_ H0']. apply unglueA in H0'. destruct H0' as [X16 H0'].
  apply unglueA in H0'. destruct H0' as [X24 H0']. apply unglueA in H0'. destruct H0' as [X32 H0'].
  apply unglueA in H0'. destruct H0' as [_ X40].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm in H48.
  apply unglueA in H48. destruct H48 as [X48 H48]. apply unglueA in H48. destruct H48 as [X56 H48].
  apply unglueA in H48. destruct H48 as [X64 H48]. apply unglueA in H48. destruct H48 as [X72 X80].
  apply unglueA in H88'. destruct H88' as [X88 H88']. apply unglueA in H88'. destruct H88' as [_ H88'].
  apply unglueA in H88'. destruct H88' as [X96 X104].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split.
  - unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zstrm0].
    split; [at_addr X56|]. split; [at_addr X64|]. split; [at_addr X72|]. split; [at_addr X80|].
    split; [at_addr X16|]. split; [at_addr X40|]. split; [at_addr X88|]. split; [at_addr X96|].
    split; [exists 0; split; [left; split; reflexivity | at_addr X48]|].
    split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
            split; [at_addr X0|]; split; [at_addr X8|]; split; [at_addr X24|]; split; [at_addr X32| at_addr X104]|].
    repeat split; lia.
  - change 112 with (48 + (40 + 24)).
    apply (proj2 (Stdio_pure.wr_at_app psegsAS m pv 48 (40 + 24) ltac:(lia) ltac:(lia))). split; [exact W0|].
    apply (proj2 (Stdio_pure.wr_at_app psegsAS m (pv + 48) 40 24 ltac:(lia) ltac:(lia))). split; [exact W48|].
    replace (pv + 48 + 40) with (pv + 88) by lia. exact W88.
Qed.

 
 

Lemma init_srepI0A : forall (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) za zf hdr S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegsAS m pv [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegsAS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_strm 0 S za zf 0) ->
  rw_cells psegsAS m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegsAS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  rw_cells psegsAS m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegsAS m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegsAS m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegsAS m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  let D := ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.dsk_placeA D S (DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.dsk_blocksA hdr L D S (DSP pv W P H B) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.dsk_apartA pv S (DSP pv W P H B) D ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.dsk_shA m D S (DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv zstrm0 D S (DSP pv W P H B) 0.
Proof.
  intros m L HA za zf hdr S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ0 HZ48 HZ88
    HC HL HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 D PL BLK APt SH.
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  destruct (init_zsrepA m za zf pv S HZ0 HZ48 HZ88 P0 P8 PH) as (ZS & WZ).
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)) in W47.
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)) in P47.
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))) in H47.
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)) in B47.
  unfold blk_bytes, blk_ush in W47, P47, H47, B47. rewrite !arr_len_init in W47, P47, H47, B47.
  cbn [p_window p_prev p_head p_pending_buf] in WIH, W47, PIH, P47, HIH, H47, BIH, B47.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.srep_defA_atI0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.dsk_wrA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.dsk_invAI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.dsk_bytesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.dsizesAI,
    DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  change Segs6a.s6a_segs with psegsAS.
  split; [exact ZS|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold ZRepA.gzh_addrA; reflexivity|].
  split; [exact (init_scalarsIA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [exact (init_arraysA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdInitRstA.dsk_rangesAI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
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
  split; [cbn [p_window]; eapply blk_bytes_cellsA; [exact HW | exact LW | exact EW | lia | lia]|].
  split; [cbn [p_prev]; eapply blk_ush_cellsA; [exact HP | exact LP | exact EP | lia | lia]|].
  split; [cbn [p_head]; eapply blk_ush_cellsA; [exact HH | exact LH | exact EH | lia | lia]|].
  split; [cbn [p_pending_buf]; eapply blk_bytes_cellsA; [exact HB | exact LB | exact EB | lia | lia]|].
  split; [exact BLK|].
  split.
  { cbn [p_window p_prev p_head p_pending_buf p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_diStmtS.adi_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  split.
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    split; [lia|]. split; [lia|]. split; [exact PL | reflexivity]. }
  exact SH.
Qed.
