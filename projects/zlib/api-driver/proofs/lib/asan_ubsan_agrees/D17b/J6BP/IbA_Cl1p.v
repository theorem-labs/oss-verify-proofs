(* ZIB_P, IbA_Cl1p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: inflateBack's
   CODELENS decode (            the loop's head +0x618 reads lenbits / lencode from the state, here.bits = lbu 1(entry)
   at +0x638; the PULL at +0x654 (s0 = the bits it counts, a0 = lenbits, a1 = lencode kept), in() at +0x6a4, its return
   +0x6a8 -> +0x648 reloading both; decoded at +0x6b0 with a2 = &lencode[BITS(lenbits)], s8 = here.bits). The
   code-length code's table has entries of at most 7 bits, so the decode pulls at most one byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the decode's side goals: the index is BITS(lenbits); here.bits off the entry *)
Local Ltac cl_side TAB :=
  rewrite ?ib_idx0_probe, ?ib_idx0_probe' by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

(* the code points: the loop's head (the decode), in()'s return, decoded *)
Definition cl_H : Z := (addr! (AddrP.f_inflateBack + 0x584)).
Definition cl_R : Z := (addr! (AddrP.f_inflateBack + 0x614)).
Definition cl_C : Z := (addr! (AddrP.f_inflateBack + 0x620)).
Definition clC_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x620))] [].
Definition clI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition clF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** the loop's head to decoded, no byte needed *)
Lemma cl_dec_hit : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits lb : Z) (codes : Z -> Z),
  getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  code_bits (codes (BITSv hold lb)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R' (zw cl_C) M s6p_rom)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv hold lb) /\ getr R' 25 = zw (code_bits (codes (BITSv hold lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits lb codes H26 H18 H21 HS HS2 HSa Hh Hb Hlb C120 C104 TAB Hcb.
  unfold cl_H, cl_C. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv hold lb))) as Rb.
  symex DPImg.psegs clC_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EAdd (EVar 32%nat) (ELit 1384)); RVal (EVar 36%nat)]
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 8); (36%nat, 256)]
    NoRegions [S; hold; bits; lb; code_bits (codes (BITSv hold lb))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x584))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-CDH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?ib_idx0_probe by lia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's head to decoded with one byte from next (bits < here.bits <= 7, have = s4 > 0) *)
Lemma cl_dec_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte lb : Z)
                           (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> (nx + 1 <= FR + 72 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x584 .. + 0x620): the
     PULL's bit counter is s0, which the loop keeps at state + 160 (inflate_table's &next argument, `mv a3,s0`):
     after a pulled byte the code reloads it (`+0x61c: ld s0,72(sp)`), so cl_dec_pull / cl_dec_ret take the
     frame cell 72(sp) and give `x8 = S + 160`; in()'s descriptor is loaded from 120(sp) at the call (1.3.1:
     kept in s9), so cl_dec_call takes the frame cell *)
  cell DPImg.psegs M (FR + 72) 8 (S + 160) ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits < code_bits (codes (BITSv hold lb)) -> code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384) /\ getr R' 8 = zw (S + 160)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte lb codes H2 H26 H18 H21 H20 HFR HFRa HS HS2 HSa Hh Hb Hlb Hhv Hnx Hby
    DfS DnF C120 C104 TAB Cnx Cby C72 WN Hcb1 Hcb2.
  unfold cl_H, cl_C. symex_pc_lit.
  assert (P6 : 2 ^ bits <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv hold lb))) as Rb.
  pose proof (code_bits_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs clC_C 60%nat [false; true; true]
    [RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EAdd (EVar 33%nat) (ELit 160))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^6); (35%nat, 7); (36%nat, 8); (37%nat, 256); (38%nat, 2^31);
     (39%nat, 2^63); (40%nat, 256); (41%nat, 256)]
    NoRegions [FR; S; hold; bits; lb; code_bits (codes (BITSv hold lb)); have; nx; byte;
               code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x584))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; rewrite ?ib_idx0_probe by lia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the decode needs a byte and have = 0: up to in()'s entry (a0 = in_desc off 120(sp), a1 = &next, ra = cl_R,
    s0 = bits) *)
Lemma cl_dec_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold bits lb : Z) (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw 0 ->
  getr R 23 = zw AddrP.f_ib_in -> cell DPImg.psegs M (FR + 120) 8 CP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  bits < code_bits (codes (BITSv hold lb)) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw cl_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold bits lb codes H2 H26 H18 H21 H20 H22 H25 HFR HFRa HS HS2 HSa HCP Hh Hb Hlb C120 C104 TAB Hcb.
  unfold cl_H, cl_R. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv hold lb))) as Rb.
  symex DPImg.psegs clI_C 40%nat [false; false]
    [RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, ELit 0);
     (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 8); (37%nat, 256); (38%nat, 2^63)]
    NoRegions [FR; S; hold; bits; lb; code_bits (codes (BITSv hold lb)); CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x584))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 in the decode: to in_fail (+0xf08), no register written *)
Lemma cl_dec_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R. symex_pc_lit.
  symex DPImg.psegs clF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x614))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: have = n, lencode / lenbits reloaded (+0x648), the byte, then decoded (bits < here.bits
    <= 7, s0 = bits) *)
Lemma cl_dec_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits n nx byte lb : Z)
                          (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits ->
  getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> (nx + 1 <= FR + 72 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  cell DPImg.psegs M (FR + 72) 8 (S + 160) ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_R) M s6p_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384) /\ getr R' 8 = zw (S + 160)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits n nx byte lb codes H2 H26 H18 H21 H8 H10 HFR HFRa HS HS2 HSa Hh Hb Hlb Hn Hnx Hby
    DfS DnF C120 C104 TAB Cnx Cby C72 WN Hcb2.
  unfold cl_R, cl_C. symex_pc_lit.
  assert (P6 : 2 ^ bits <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs clC_C 60%nat [true; true]
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 39%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat); RVal (EAdd (EVar 33%nat) (ELit 160))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^6); (35%nat, 7); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 8); (40%nat, 256)]
    NoRegions [FR; S; hold; bits; n; nx; byte; lb; code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x614))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDR" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; rewrite ?ib_idx0_probe by lia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
