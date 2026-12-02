(* ZIB_P, arm group Stored + Type + Done (g-residue): the STORED copy loop's walks on the plain image (            the
   head +0x3ac (PULL), in()'s return +0x3bc, the left check +0x3c4 (ROOM), out()'s return +0x3e4, the copy size
   +0x3e8, memcpy's call +0x37c and return +0x380, the end +0x4f4 / +0xb48), the P twins of J6B/IbA_Stored's second
   half (       ).  In the loop s0 = length, then copy (memcpy's return reloads length from state + 92); s8 = copy
   until `li s8,24`; s2 / s5 = out / out_desc; no UBSan pointer checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbA_Stored1p.
Import ListNotations.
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.

Definition sto_P : Z := (addr! (AddrP.f_inflateBack + 0x3ac)).    (* the left check *)
Definition sto_IR : Z := (addr! (AddrP.f_inflateBack + 0x3a4)).   (* in()'s return *)
Definition sto_MR : Z := (addr! (AddrP.f_inflateBack + 0x36c)).   (* memcpy's return *)
Definition sto_OR : Z := (addr! (AddrP.f_inflateBack + 0x3cc)).   (* out()'s return *)
Definition icP_C : cfg := CFG [] [] [] [sto_P] [].
Definition icM_C : cfg := CFG [] [] [] [AddrP.f_memcpy] [].
Definition icO_C : cfg := CFG [] [] [ELit AddrP.f_ib_out] [AddrP.f_ib_out] [].
Definition icL_C : cfg := CFG [] [] [] [pcb_leave] [].
Definition icF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

Lemma sto_c_go : forall (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R' (zw sto_P) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R have H20 Hh. unfold sto_C, sto_P. symex_pc_lit.
  symex DPImg.psegs icP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x394))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CGO" G end.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma sto_c_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x354 .. + 0x3e4): in()'s
     descriptor is loaded from 120(sp) at the call (`ld a0,120(sp)`; 1.3.1 kept it in s9), so sto_c_call takes
     the frame cell; s9 holds copy through the memcpy (sto_p_copy), and s8 stays state + 168 (no `s8 = 24`
     after the copy: the parts `x24 = 24` of sto_m_back / sto_m_end are gone) *)
  getr R 2 = zw FR -> getr R 21 = zw 0 -> cell DPImg.psegs M (FR + 120) 8 CP -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_C) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw sto_IR
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 C120 H22 HFR HFRa HCP.
  unfold sto_C, sto_IR. symex_pc_lit.
  symex DPImg.psegs isI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x394))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CCALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

Lemma sto_ir_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_IR) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_IR. symex_pc_lit.
  symex DPImg.psegs icF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRF" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

Lemma sto_ir_go : forall (M : word -> option byte) (R : bvmap 5 word) (n : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_IR) M s6p_rom) (mkst R' (zw sto_P) M s6p_rom)
    /\ getr R' 21 = zw n /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R n H10 Hn. unfold sto_IR, sto_P. symex_pc_lit.
  symex DPImg.psegs icP_C 5%nat [false] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [n] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRG" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** from the left check (left <> 0): copy = min(length, have, left) (+0x3e8 .. +0x3fc), up to
    memcpy(put, next, copy) (s0 = s8 = copy) *)
Lemma sto_p_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 ->
  0 < PP < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell DPImg.psegs M (FR + 128) 8 nx ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_P) M s6p_rom) (mkst R' (zw AddrP.f_memcpy) M s6p_rom)
    /\ getr R' 10 = zw PP /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) left)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) left)
    /\ getr R' 25 = zw (Z.min (Z.min len have) left)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR len have left PP nx H2 H8 H20 H19 H27 HFR HL Hh Hl HPP Hnx Cnx.
  unfold sto_P, sto_MR. symex_pc_lit.
  destruct (Z_lt_le_dec len have) as [D1|D1]; destruct (Z_lt_le_dec (Z.min len have) left) as [D2|D2].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_l len left) by lia.
    symex DPImg.psegs icM_C 20%nat [true; true; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-PC1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_r len left) by lia.
    symex DPImg.psegs icM_C 20%nat [true; true; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-PC2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_l have left) by lia.
    symex DPImg.psegs icM_C 20%nat [true; false; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-PC3" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_r have left) by lia.
    symex DPImg.psegs icM_C 20%nat [true; false; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-PC4" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.

(** left = 0 (ROOM): left = wsize, put = window, whave = wsize, up to out(out_desc, window, wsize) *)
Lemma sto_p_out : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws have : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw 0 -> getr R 18 = zw CP -> getr R 9 = zw AddrP.f_ib_out ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> (S + 88 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 88) 8 W ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_P) M s6p_rom)
                (mkst R' (zw AddrP.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw sto_OR
    /\ getr R' 20 = zw ws /\ getr R' 26 = zw W
    /\ (forall q, reg_in q [1; 10; 11; 12; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws have H2 H26 H19 H21 H18 HFR HS HSa HCP HW Hws HSF Cws CW WS.
  unfold sto_P, sto_OR. symex_pc_lit.
  symex DPImg.psegs icO_C 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, ELit 0); (18, EVar 38%nat); (9, ELit AddrP.f_ib_out)]
    [(32%nat, 2^63); (33%nat, 2^63); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [FR; S; 0; 0; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3ac))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-POUT" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** out() said stop: s0 = 0, ret = Z_BUF_ERROR (+0xf90, +0xf14), to inf_leave *)
Lemma sto_or_stop : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 1 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_OR) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5)
    /\ (forall q, reg_in q [8; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_OR, pcb_leave. symex_pc_lit.
  symex DPImg.psegs icL_C 10%nat [true] (@nil (option expr)) [(10, ELit 1)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** out() went on (a0 = 0): copy = min(length, have, wsize), up to memcpy(window, next, copy) *)
Lemma sto_or_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have ws W nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 10 = zw 0 -> getr R 21 = zw have -> getr R 20 = zw ws ->
  getr R 26 = zw W ->
  0 < FR < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < ws < 2 ^ 31 ->
  0 < W < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell DPImg.psegs M (FR + 128) 8 nx ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_OR) M s6p_rom) (mkst R' (zw AddrP.f_memcpy) M s6p_rom)
    /\ getr R' 10 = zw W /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) ws)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) ws)
    /\ getr R' 25 = zw (Z.min (Z.min len have) ws)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR len have ws W nx H2 H8 H10 H20 H19 H27 HFR HL Hh Hl HW Hnx Cnx.
  unfold sto_OR, sto_MR. symex_pc_lit.
  destruct (Z_lt_le_dec len have) as [D1|D1]; destruct (Z_lt_le_dec (Z.min len have) ws) as [D2|D2].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_l len ws) by lia.
    symex DPImg.psegs icM_C 20%nat [false; true; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OC1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_r len ws) by lia.
    symex DPImg.psegs icM_C 20%nat [false; true; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OC2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_l have ws) by lia.
    symex DPImg.psegs icM_C 20%nat [false; false; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OC3" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_r have ws) by lia.
    symex DPImg.psegs icM_C 20%nat [false; false; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x3cc))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OC4" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.

(** memcpy's return: next += copy, put += copy, have / left / length -= copy; on round (length <> 0) *)
Lemma sto_m_back : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 25 = zw cp -> getr R 21 = zw have ->
  getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp <= len -> len < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 -> cp < len ->
  (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M (S + 108) 4 len ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_MR) M s6p_rom)
                (mkst R' (zw sto_C) (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + cp)))
                                            (zw (S + 108)) (Z_to_le_bytes 4 (len - cp))) s6p_rom)
    /\ getr R' 21 = zw (have - cp) /\ getr R' 20 = zw (left - cp) /\ getr R' 8 = zw (len - cp)
    /\ getr R' 26 = zw (PP + cp)
    /\ (forall q, reg_in q [8; 10; 11; 20; 21; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp len have left PP nx H2 H26 H8 H24 H20 H19 H27 HFR HS HSa Hcp HL Hh Hl HPP HPl Hnx Hnh Hlt
    HSF Cnx Clen WN WS.
  unfold sto_MR, sto_C. symex_pc_lit.
  symex DPImg.psegs isC_C 30%nat [false] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
     (26, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
     (40%nat, 65536)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x36c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-MB" G end.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r in Hms; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
Qed.

(** ... the last copy (length = copy): hold = bits = 0, mode = TYPE, to the dispatch *)
Lemma sto_m_end : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 25 = zw cp -> getr R 21 = zw have ->
  getr R 20 = zw left -> getr R 26 = zw PP ->
  0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 ->
  (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M (S + 108) 4 cp -> cell DPImg.psegs M (FR + 64) 8 TYPE ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_MR) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + cp)))
                                                       (zw (S + 108)) (Z_to_le_bytes 4 0))
                                               (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6p_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 10 = zw TYPE /\ getr R' 26 = zw (PP + cp)
    /\ getr R' 21 = zw (have - cp) /\ getr R' 20 = zw (left - cp)
    /\ (forall q, reg_in q [8; 10; 11; 18; 20; 21; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp have left PP nx H2 H26 H8 H24 H20 H19 H27 HFR HS HSa Hcp Hh Hl HPP HPl Hnx Hnh
    HSF Cnx Clen C64 WN WS.
  unfold sto_MR, pcb_disp. symex_pc_lit. unfold TYPE in C64.
  symex DPImg.psegs isD_C 40%nat [true]
    [RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
     (26, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 65536); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x36c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ME" G end.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r, ?Z.sub_diag in Hms; unfold TYPE; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; rz|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.
End FXG.
