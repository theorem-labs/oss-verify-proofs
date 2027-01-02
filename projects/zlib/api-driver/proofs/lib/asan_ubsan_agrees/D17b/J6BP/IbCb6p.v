(* ZIB_P, P-CB (g-residue): dsl.c's inflateBack callbacks ib_in / ib_out on the plain dsl image (set 16; table form,
   AddrP) as SymEx2 runs (msteps), the P twin of           (          ,        ).  The top statements ib_in_run and
   ib_out_run are IbCb6's over DPImg.psegs / s6p_rom; only the clobbered-register lists differ (P's callbacks use
   a0 .. a6).  The P code has no alignment guards, and ib_out keeps h in a3 across the fold, storing it at every trip
   (                , Callbacks).  The model: DslSpec/ZArmsGen.ib_in / ib_out over the ctx cells of
   ZiBackStmtDP.ibctx_cells (in @0, in_n @8, served @12, total @16, calls @24, stopped @32, pad @36, h @40). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SymExec.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac rest := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_in(ctx = cp, &next = np): served once; the memory after the call (IbCb6's) *)
Definition ibin_mem (M : word -> option byte) (cp np inp : Z) (served : bool) (bs : list Z) : word -> option byte :=
  if served then M
  else match bs with
       | [] => M
       | _ :: _ => wbytes (wbytes M (zw (cp + 12)) (Z_to_le_bytes 4 1)) (zw np) (Z_to_le_bytes 8 inp)
       end.

Lemma ib_in_run : forall (M : word -> option byte) (R : bvmap 5 word) (cp np inp : Z) (served : bool) (bs : list Z) (ra : word),
  getr R 10 = zw cp -> getr R 11 = zw np -> getr R 1 = ra -> ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < np -> np mod 8 = 0 -> np + 8 < 2 ^ 63 ->
  0 <= inp < 2 ^ 64 -> zlength bs < 2 ^ 31 ->
  cell DPImg.psegs M cp 8 inp -> cell DPImg.psegs M (cp + 8) 4 (zlength bs) ->
  cell DPImg.psegs M (cp + 12) 4 (if served then 1 else 0) ->
  (forall x : word, cp + 12 <= bv_unsigned x < cp + 16 -> M x <> None) ->
  (forall x : word, np <= bv_unsigned x < np + 8 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' ra (ibin_mem M cp np inp served bs) s6p_rom)
    /\ getr R' 10 = zw (zlength (snd (ZArmsGen.ib_in (served, bs))))
    /\ (forall k, reg_in k [10; 12; 13; 14]%bv = false -> getr R' k = getr R k).
Proof.
  intros M R cp np inp served bs ra H10 H11 H1 HRA Hcp0 Hcpa Hcp1 Hnp0 Hnpa Hnp1 Hinp Hbs C0 C8 C12 W12 WN.
  subst ra. symex_pc_lit.
  assert (BL0 : 0 <= zlength bs) by (unfold zlength; lia).
  destruct served.
  - symex DPImg.psegs (CFG [] [] [EVar 1%nat] [] []) 30%nat [false] [RVal (ELit 1)]
      [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [cp; np] NoVals F0 F0'
      (mkst R (zw AddrP.f_ib_in) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_IN1" G end.
    exists R'. split; [cbn [ibin_mem]; exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
  - destruct bs as [|b0 bs'].
    + change (zlength (@nil Z)) with 0 in C8.
      symex DPImg.psegs (CFG [] [] [EVar 1%nat] [] []) 30%nat [true; true] [RVal (ELit 0); RVal (ELit 0)]
        [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [cp; np] NoVals F0 F0'
        (mkst R (zw AddrP.f_ib_in) M s6p_rom) R' HR Hfr Hms.
      all: try side. all: rest.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_IN2" G end.
      exists R'. split; [cbn [ibin_mem]; exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
    + assert (BLc : 0 < zlength (b0 :: bs')) by (unfold zlength; cbn [length]; lia).
      symex DPImg.psegs (CFG [] [] [EVar 1%nat] [] []) 30%nat [true; false]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
        [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^64)] NoRegions
        [cp; np; zlength (b0 :: bs'); inp] NoVals F0 F0'
        (mkst R (zw AddrP.f_ib_in) M s6p_rom) R' HR Hfr Hms.
      all: try side. all: rest.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_IN3" G end.
      exists R'. split; [cbn [ibin_mem]; exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
Qed.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_out(ctx = cp, buf = p, len = n): calls++; h := the FNV fold of buf (h in a3 through the loop, stored at
    cp + 40 every trip); total += len; stopped := 1 and answer 1 iff total > IB_OUT_MAX.  Head (+0x0 .. +0x2c),
    one trip of the fold (+0x2c .. +0x44), the loop, the tail (+0x44 .. ret). *)
Definition ibo_C : cfg := CFG [] [] [EVar 1%nat] [addr! (AddrP.f_ib_out + 0x2c); addr! (AddrP.f_ib_out + 0x44)] [].

(* the machine stores h * prime unreduced; its 8 bytes are fnv_step's (IbCb6's) *)
Lemma fnv_le8 : forall h b, Z_to_le_bytes 8 (DslBytes.fnv_step h b) = Z_to_le_bytes 8 (Z.lxor h b * 1099511628211).
Proof.
  intros h b. rewrite <- (SymExec.Z_to_le_bytes_mod 8 (DslBytes.fnv_step h b)), <- (SymExec.Z_to_le_bytes_mod 8 (Z.lxor h b * _)).
  change (8 * Z.of_nat 8) with 64. rewrite DslBytes.fnv_step_spec. change DslBytes.two64 with (2 ^ 64).
  change DslBytes.fnv_prime with 1099511628211. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma fnv_zw : forall h b, zw (Z.lxor h b * 1099511628211) = zw (DslBytes.fnv_step h b).
Proof.
  intros h b. rewrite DslBytes.fnv_step_spec. change DslBytes.two64 with (2 ^ 64).
  change DslBytes.fnv_prime with 1099511628211. rewrite <- zw_mod. reflexivity.
Qed.
Lemma fnv_range : forall h b, 0 <= DslBytes.fnv_step h b < 2 ^ 64.
Proof. intros h b. rewrite DslBytes.fnv_step_spec. change DslBytes.two64 with (2 ^ 64). apply Z.mod_pos_bound. lia. Qed.

(** the head: calls++ (at cp + 24); n = 0 -> the tail; else a2 = n (zero-extended), a3 = h (from cp + 40),
    a4 = p + n (the fold's end), a5 = the FNV prime, then the loop *)
Lemma ib_out_head : forall (M : word -> option byte) (R : bvmap 5 word) (cp p n c h : Z),
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw n ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> p + n < 2 ^ 63 -> 0 <= n < 2 ^ 31 -> 0 <= c < 2 ^ 62 ->
  0 <= h < 2 ^ 64 ->
  cell DPImg.psegs M (cp + 24) 8 c -> cell DPImg.psegs M (cp + 40) 8 h ->
  (forall x : word, cp + 24 <= bv_unsigned x < cp + 32 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_out) M s6p_rom)
                (mkst R' (if n =? 0 then ((waddr! (AddrP.f_ib_out + 0x44)) : word) else ((waddr! (AddrP.f_ib_out + 0x2c)) : word))
                      (wbytes M (zw (cp + 24)) (Z_to_le_bytes 8 (c + 1))) s6p_rom)
    /\ getr R' 10 = zw cp /\ getr R' 12 = zw n
    /\ (n <> 0 -> getr R' 11 = zw p /\ getr R' 13 = zw h /\ getr R' 14 = zw (p + n) /\ getr R' 15 = zw DslBytes.fnv_prime)
    /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp p n c h H10 H11 H12 Hcp0 Hcpa Hcp1 Hp0 Hpn Hn Hc Hh Cc Ch W24.
  symex_pc_lit.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - subst n.
    symex DPImg.psegs ibo_C 20%nat [true] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^62); (35%nat, 2^31)] NoRegions
      [cp; p; c; 0] NoVals F0 F0'
      (mkst R (zw AddrP.f_ib_out) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_HEAD0" G end.
    exists R'. split; [exact Hms|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [rewrite (Hfr 12%bv) by reflexivity; exact H12|].
    split; [intros []; reflexivity| fr_weak Hfr].
  - symex DPImg.psegs ibo_C 20%nat [false] [RVal (EVar 34%nat); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^62); (35%nat, 2^31); (36%nat, 2^64)] NoRegions
      [cp; p; c; n; h] NoVals F0 F0'
      (mkst R (zw AddrP.f_ib_out) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_HEAD1" G end.
    exists R'. split; [exact Hms|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [| fr_weak Hfr].
    intros _. split; [rewrite (Hfr 11%bv) by reflexivity; exact H11|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity.
Qed.

(** one trip of the fold at +0x2c: b = buf[i] (lbu a6), a1 = p + i + 1, a3 = (h ^ b) * prime, stored at cp + 40;
    back to +0x2c, or the tail when i + 1 = n *)
Lemma ib_out_trip : forall (M : word -> option byte) (R : bvmap 5 word) (cp p n i h b : Z),
  getr R 10 = zw cp -> getr R 11 = zw (p + i) -> getr R 13 = zw h -> getr R 14 = zw (p + n) ->
  getr R 15 = zw DslBytes.fnv_prime ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> 0 <= i < n -> n < 2 ^ 31 -> p + n < 2 ^ 63 ->
  0 <= h < 2 ^ 64 -> 0 <= b < 256 ->
  cell DPImg.psegs M (p + i) 1 b ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R ((waddr! (AddrP.f_ib_out + 0x2c)) : word) M s6p_rom)
                (mkst R' (if i + 1 =? n then ((waddr! (AddrP.f_ib_out + 0x44)) : word) else ((waddr! (AddrP.f_ib_out + 0x2c)) : word))
                      (wbytes M (zw (cp + 40)) (Z_to_le_bytes 8 (DslBytes.fnv_step h b))) s6p_rom)
    /\ getr R' 11 = zw (p + i + 1) /\ getr R' 13 = zw (DslBytes.fnv_step h b)
    /\ (forall q, reg_in q [11; 13; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp p n i h b H10 H11 H13 H14 H15 Hcp0 Hcpa Hcp1 Hp0 Hi Hn31 Hpn Hh Hb Cb W40.
  destruct (Z.eqb_spec (i + 1) n) as [K1|K1].
  - symex DPImg.psegs ibo_C 20%nat [false] [RVal (EVar 37%nat)]
      [(10, EVar 32%nat); (11, EAdd (EVar 33%nat) (EVar 35%nat)); (13, EVar 36%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat));
       (15, ELit DslBytes.fnv_prime)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 256)] NoRegions
      [cp; p; n; i; h; b] NoVals F0 F0'
      (mkst R ((waddr! (AddrP.f_ib_out + 0x2c)) : word) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_TRIP1" G end.
    exists R'. split; [rewrite fnv_le8; exact Hms|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; rewrite <- fnv_zw; f_equal; mlia| fr_weak Hfr].
  - symex DPImg.psegs ibo_C 20%nat [true] [RVal (EVar 37%nat)]
      [(10, EVar 32%nat); (11, EAdd (EVar 33%nat) (EVar 35%nat)); (13, EVar 36%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat));
       (15, ELit DslBytes.fnv_prime)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 256)] NoRegions
      [cp; p; n; i; h; b] NoVals F0 F0'
      (mkst R ((waddr! (AddrP.f_ib_out + 0x2c)) : word) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_TRIP2" G end.
    exists R'. split; [rewrite fnv_le8; exact Hms|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; rewrite <- fnv_zw; f_equal; mlia| fr_weak Hfr].
Qed.

(** the fold's loop: k >= 1 trips over buf[i .. n), n = i + k; h in a3, and at cp + 40 after every trip *)
Lemma ib_out_loop : forall (k : nat) (M : word -> option byte) (R : bvmap 5 word) (cp p n i h : Z) (win : arr),
  (1 <= k)%nat -> i + Z.of_nat k = n ->
  getr R 10 = zw cp -> getr R 11 = zw (p + i) -> getr R 13 = zw h -> getr R 14 = zw (p + n) ->
  getr R 15 = zw DslBytes.fnv_prime ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> 0 <= i -> n < 2 ^ 31 -> p + n < 2 ^ 63 ->
  0 <= h < 2 ^ 64 -> (forall j, 0 <= j < Z.of_nat k -> 0 <= arr_get win (i + j) < 256) ->
  cells DPImg.psegs M (p + i) 1 1 (Z.of_nat k) (fun j => arr_get win (i + j)) ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  (p + n <= cp + 40 \/ cp + 48 <= p + i) ->
  exists R' M', msteps DPImg.psegs (mkst R ((waddr! (AddrP.f_ib_out + 0x2c)) : word) M s6p_rom)
                   (mkst R' ((waddr! (AddrP.f_ib_out + 0x44)) : word) M' s6p_rom)
    /\ cell DPImg.psegs M' (cp + 40) 8 (DslBytes.fnv_fold h (arr_slice_nat win i k))
    /\ (forall q, reg_in q [11; 13; 16]%bv = false -> getr R' q = getr R q)
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  induction k as [|k IH]; intros M R cp p n i h win Hk Hkn H10 H11 H13 H14 H15 Hcp0 Hcpa Hcp1 Hp0 Hi0 Hn31 Hpn Hh Hwin
    Cb W40 Hdj; [lia|].
  assert (Cb0 : cell DPImg.psegs M (p + i) 1 (arr_get win i)).
  { pose proof (Cb 0 ltac:(lia)) as C. cbv beta in C. rewrite Z.mul_0_r, !Z.add_0_r in C. exact C. }
  pose proof (Hwin 0 ltac:(lia)) as Hb. rewrite Z.add_0_r in Hb.
  destruct (ib_out_trip M R cp p n i h (arr_get win i) H10 H11 H13 H14 H15 Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) Hn31 Hpn Hh Hb
              Cb0 W40) as (R1 & MS1 & R1_11 & R1_13 & FR1).
  set (M1 := wbytes M (zw (cp + 40)) (Z_to_le_bytes 8 (DslBytes.fnv_step h (arr_get win i)))) in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (apply wbytes_grows).
  assert (O1 : forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M1 x = M x).
  { intros x Hx. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
  destruct k as [|k'].
  - (* the last trip *)
    replace (i + 1 =? n) with true in MS1 by (symmetry; apply Z.eqb_eq; lia). cbv iota in MS1.
    exists R1, M1. split; [exact MS1|].
    split.
    { cbn [arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left]. subst M1. apply cell_write_same; lia. }
    split; [exact FR1|]. split; [exact G1| exact O1].
  - (* more trips: the IH from p + (i + 1) *)
    replace (i + 1 =? n) with false in MS1 by (symmetry; apply Z.eqb_neq; lia). cbv iota in MS1.
    pose proof (fnv_range h (arr_get win i)) as Hh1.
    destruct (IH M1 R1 cp p n (i + 1) (DslBytes.fnv_step h (arr_get win i)) win ltac:(lia) ltac:(lia)
                ltac:(rewrite (FR1 10%bv) by reflexivity; exact H10) ltac:(rewrite R1_11; f_equal; lia) R1_13
                ltac:(rewrite (FR1 14%bv) by reflexivity; exact H14) ltac:(rewrite (FR1 15%bv) by reflexivity; exact H15)
                Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) Hn31 Hpn Hh1
                ltac:(intros j Hj; replace (i + 1 + j) with (i + (j + 1)) by lia; apply Hwin; lia)
                ltac:(intros j Hj; cbv beta;
                      replace (p + (i + 1) + 1 * j) with (p + i + 1 * (j + 1)) by lia;
                      replace (i + 1 + j) with (i + (j + 1)) by lia;
                      subst M1; apply cell_write_other; [apply (Cb (j + 1)); lia| lia| lia| lia|
                        rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                ltac:(intros x Hx; apply G1, W40, Hx) ltac:(lia))
      as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
    exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
    split.
    { replace (arr_slice_nat win i (S (S k'))) with (arr_get win i :: arr_slice_nat win (i + 1) (S k')) by reflexivity.
      unfold DslBytes.fnv_fold in *. cbn [fold_left]. exact C2. }
    split; [intros q Hq; rewrite (FR2 q Hq); exact (FR1 q Hq)|].
    split; [intros x Hx; apply G2, G1, Hx|].
    intros x Hx. rewrite (O2 x Hx). apply O1, Hx.
Qed.

(** the tail at +0x44: total += len (at cp + 16); stop iff the total passes IB_OUT_MAX (`bltu total, read_stage+0xbdd0`), and
    then stopped := 1 (at cp + 32); a0 = stop (IbCb6's ibo_tail_mem) *)
Definition ibo_tail_mem (M : word -> option byte) (cp t' : Z) : word -> option byte :=
  let M1 := wbytes M (zw (cp + 16)) (Z_to_le_bytes 8 t') in
  if DslZlib.IB_OUT_MAX <? t' then wbytes M1 (zw (cp + 32)) (Z_to_le_bytes 4 1) else M1.

Lemma ib_out_tail : forall (M : word -> option byte) (R : bvmap 5 word) (cp n t : Z) (ra : word),
  getr R 10 = zw cp -> getr R 12 = zw n -> getr R 1 = ra -> ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 <= n < 2 ^ 31 -> 0 <= t <= DslZlib.IB_OUT_MAX ->
  cell DPImg.psegs M (cp + 16) 8 t ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 24 -> M x <> None) ->
  (forall x : word, cp + 32 <= bv_unsigned x < cp + 36 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R ((waddr! (AddrP.f_ib_out + 0x44)) : word) M s6p_rom)
                (mkst R' ra (ibo_tail_mem M cp (t + n)) s6p_rom)
    /\ getr R' 10 = zw (if DslZlib.IB_OUT_MAX <? t + n then 1 else 0)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp n t ra H10 H12 H1 HRA Hcp0 Hcpa Hcp1 Hn Ht Ct W16 W32.
  subst ra. symex_pc_lit. unfold ibo_tail_mem. unfold DslZlib.IB_OUT_MAX in *.
  destruct (Z.ltb_spec 262144 (t + n)) as [ST|ST].
  - symex DPImg.psegs ibo_C 20%nat [false] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; 0; t; n] NoVals F0 F0'
      (mkst R ((waddr! (AddrP.f_ib_out + 0x44)) : word) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_TAIL1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
  - symex DPImg.psegs ibo_C 20%nat [true] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; 0; t; n] NoVals F0 F0'
      (mkst R ((waddr! (AddrP.f_ib_out + 0x44)) : word) M s6p_rom) R' HR Hfr Hms.
    all: try side. all: rest.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_TAIL2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
Qed.

Local Lemma agree_out1 : forall (M M' : word -> option byte) a n,
  (forall x : word, ~ (a <= bv_unsigned x < a + n) -> M' x = M x) -> agree_out [(a, n)] M M'.
Proof. intros M M' a n H x Hx. apply H. intros Hin. apply Hx. left. exact Hin. Qed.
Local Lemma disj1 : forall a n b w, (b + w <= a \/ a + n <= b) -> disj_franges [(a, n)] b w.
Proof. intros a n b w Hd x Hx [Hin|[]]. lia. Qed.

(** ib_out(ctx = cp, buf = the window at p, len = n): IbCb6.ib_out_run's statement on P (clobbers a0 .. a6) *)
Lemma ib_out_run : forall (M : word -> option byte) (R : bvmap 5 word) (cp p n : Z) (win : arr) (oc : ZArmsGen.ib_outst)
                          (ra : word),
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw n -> getr R 1 = ra -> ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> p + n < 2 ^ 63 -> 0 <= n < 2 ^ 31 ->
  0 <= ZArmsGen.ibo_total oc <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls oc < 2 ^ 62 ->
  0 <= ZArmsGen.ibo_h oc < 2 ^ 64 -> (forall j, 0 <= j < n -> 0 <= arr_get win j < 256) ->
  cell DPImg.psegs M (cp + 16) 8 (ZArmsGen.ibo_total oc) -> cell DPImg.psegs M (cp + 24) 8 (ZArmsGen.ibo_calls oc) ->
  cell DPImg.psegs M (cp + 32) 4 (ZArmsGen.ibo_stopped oc) -> cell DPImg.psegs M (cp + 40) 8 (ZArmsGen.ibo_h oc) ->
  cells DPImg.psegs M p 1 1 n (arr_get win) ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  (p + n <= cp + 16 \/ cp + 48 <= p) ->
  let r := ZArmsGen.ib_out oc (arr_slice win 0 n) in
  exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_out) M s6p_rom) (mkst R' ra M' s6p_rom)
    /\ getr R' 10 = zw (if snd r then 1 else 0)
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R' q = getr R q)
    /\ cell DPImg.psegs M' (cp + 16) 8 (ZArmsGen.ibo_total (fst r)) /\ cell DPImg.psegs M' (cp + 24) 8 (ZArmsGen.ibo_calls (fst r))
    /\ cell DPImg.psegs M' (cp + 32) 4 (ZArmsGen.ibo_stopped (fst r)) /\ cell DPImg.psegs M' (cp + 40) 8 (ZArmsGen.ibo_h (fst r))
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (cp + 16 <= bv_unsigned x < cp + 36) -> ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  intros M R cp p n win oc ra H10 H11 H12 H1 HRA Hcp0 Hcpa Hcp1 Hp0 Hpn Hn Hto Hca Hh Hwin Ct Cc Cs Ch Cb W Hdj r.
  set (t := ZArmsGen.ibo_total oc) in *. set (c := ZArmsGen.ibo_calls oc) in *.
  set (s := ZArmsGen.ibo_stopped oc) in *. set (h := ZArmsGen.ibo_h oc) in *.
  assert (LEN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n) = n).
  { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n)) with (zlength (arr_slice win 0 n)).
    rewrite arr_slice_length. lia. }
  destruct (ib_out_head M R cp p n c h H10 H11 H12 Hcp0 Hcpa Hcp1 Hp0 Hpn Hn ltac:(lia) Hh Cc Ch
              ltac:(intros x Hx; apply W; lia)) as (R1 & MS1 & R1_10 & R1_12 & R1_N & FR1).
  set (M1 := wbytes M (zw (cp + 24)) (Z_to_le_bytes 8 (c + 1))) in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (apply wbytes_grows).
  assert (O1 : forall x : word, ~ (cp + 24 <= bv_unsigned x < cp + 32) -> M1 x = M x).
  { intros x Hx. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
  assert (Cc1 : cell DPImg.psegs M1 (cp + 24) 8 (c + 1)) by (subst M1; apply cell_write_same; lia).
  assert (Ct1 : cell DPImg.psegs M1 (cp + 16) 8 t)
    by (subst M1; apply cell_write_other; [exact Ct| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]).
  assert (Ch1 : cell DPImg.psegs M1 (cp + 40) 8 h)
    by (subst M1; apply cell_write_other; [exact Ch| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]).
  (* the fold: M2 at the tail's entry, with the folded h at cp + 40 *)
  assert (FOLD : exists R2 M2, msteps DPImg.psegs (mkst R1 (if n =? 0 then ((waddr! (AddrP.f_ib_out + 0x44)) : word)
                                                            else ((waddr! (AddrP.f_ib_out + 0x2c)) : word)) M1 s6p_rom)
                                 (mkst R2 ((waddr! (AddrP.f_ib_out + 0x44)) : word) M2 s6p_rom)
                   /\ cell DPImg.psegs M2 (cp + 40) 8 (DslBytes.fnv_fold h (arr_slice win 0 n))
                   /\ (forall q, reg_in q [11; 13; 16]%bv = false -> getr R2 q = getr R1 q)
                   /\ (forall x : word, M1 x <> None -> M2 x <> None)
                   /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M2 x = M1 x)).
  { destruct (Z.eqb_spec n 0) as [N0|N0].
    - exists R1, M1. split; [apply mst_refl|].
      split.
      { subst n. unfold arr_slice. cbn [Z.to_nat arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left]. exact Ch1. }
      split; [intros; reflexivity|]. split; [intros x Hx; exact Hx| intros; reflexivity].
    - destruct (R1_N N0) as (R1_11 & R1_13 & R1_14 & R1_15).
      destruct (ib_out_loop (Z.to_nat n) M1 R1 cp p n 0 h win ltac:(lia) ltac:(lia) R1_10
                  ltac:(rewrite R1_11; f_equal; lia) R1_13 R1_14 R1_15
                  Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) ltac:(lia) Hpn Hh
                  ltac:(intros j Hj; rewrite Z.add_0_l; apply Hwin; lia)
                  ltac:(intros j Hj; cbv beta; rewrite Z.add_0_r, Z.add_0_l; subst M1;
                        apply cell_write_other; [apply Cb; lia| lia| lia| lia|
                                                 rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                  ltac:(intros x Hx; apply G1, W; lia) ltac:(lia))
        as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
      exists R2, M2. split; [exact MS2|]. split; [exact C2|]. split; [exact FR2|]. split; [exact G2| exact O2]. }
  destruct FOLD as (R2 & M2 & MS2 & Ch2 & FR2 & G2 & O2).
  assert (A2 : agree_out [(cp + 40, 8)] M1 M2) by (apply agree_out1; intros x Hx; apply O2; lia).
  destruct (ib_out_tail M2 R2 cp n t ra
              ltac:(rewrite (FR2 10%bv) by reflexivity; exact R1_10) ltac:(rewrite (FR2 12%bv) by reflexivity; exact R1_12)
              ltac:(rewrite (FR2 1%bv), (FR1 1%bv) by reflexivity; exact H1) HRA Hcp0 Hcpa Hcp1 Hn Hto
              ltac:(apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Ct1])
              ltac:(intros x Hx; apply G2, G1, W; lia) ltac:(intros x Hx; apply G2, G1, W; lia))
    as (R3 & MS3 & R3_10 & FR3).
  set (M3 := ibo_tail_mem M2 cp (t + n)) in *.
  assert (Cc2 : cell DPImg.psegs M2 (cp + 24) 8 (c + 1))
    by (apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Cc1]).
  assert (Cs2 : cell DPImg.psegs M2 (cp + 32) 4 s).
  { apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia|].
    subst M1. apply cell_write_other; [exact Cs| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]. }
  assert (O3 : forall x : word, ~ (cp + 16 <= bv_unsigned x < cp + 24) -> ~ (cp + 32 <= bv_unsigned x < cp + 36) -> M3 x = M2 x).
  { intros x Hx1 Hx2. subst M3. unfold ibo_tail_mem.
    destruct (DslZlib.IB_OUT_MAX <? t + n);
      rewrite ?wbytes_inside by (rewrite ?length_Z_to_le_bytes; lia); reflexivity. }
  assert (A3 : agree_out [(cp + 16, 8); (cp + 32, 4)] M2 M3).
  { intros x Hx. apply O3; intros Hin; apply Hx; cbn [in_franges]; lia. }
  assert (D3 : forall b w, b + w <= cp + 16 \/ cp + 24 <= b -> b + w <= cp + 32 \/ cp + 36 <= b ->
                 disj_franges [(cp + 16, 8); (cp + 32, 4)] b w).
  { intros b w Hd1 Hd2 x Hx [Hin|[Hin|[]]]; lia. }
  exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
  unfold r, ZArmsGen.ib_out. rewrite LEN. fold t c s h.
  subst M3. unfold ibo_tail_mem in *. unfold DslZlib.IB_OUT_MAX in *.
  destruct (Z.ltb_spec 262144 (t + n)) as [ST|ST];
    [ try rewrite (proj2 (Z.ltb_lt _ _) ST) in A3, O3, R3_10
    | try rewrite (proj2 (Z.ltb_ge _ _) ST) in A3, O3, R3_10 ];
    cbv iota in A3, O3, R3_10 |- *;
    cbn [fst snd ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h].
  - split; [exact R3_10|].
    split.
    { intros q Hq. rewrite (FR3 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split.
    { apply cell_write_other; [apply cell_write_same; lia| lia| lia| lia| rewrite length_Z_to_le_bytes; lia|
                                         rewrite length_Z_to_le_bytes; lia]. }
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply D3; lia| lia| lia| exact Cc2]|].
    split; [apply cell_write_same; lia|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply D3; lia| lia| lia| exact Ch2]|].
    split; [intros x Hx; apply wbytes_grows, wbytes_grows, G2, G1, Hx|].
    intros x Hx1 Hx2. rewrite (O3 x) by lia. rewrite (O2 x) by lia. apply O1. lia.
  - split; [exact R3_10|].
    split.
    { intros q Hq. rewrite (FR3 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split; [apply cell_write_same; lia|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply D3; lia| lia| lia| exact Cc2]|].
    split; [apply cell_write_other; [exact Cs2| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply D3; lia| lia| lia| exact Ch2]|].
    split; [intros x Hx; apply wbytes_grows, G2, G1, Hx|].
    intros x Hx1 Hx2. rewrite (O3 x) by lia. rewrite (O2 x) by lia. apply O1. lia.
Qed.
End FXG.
