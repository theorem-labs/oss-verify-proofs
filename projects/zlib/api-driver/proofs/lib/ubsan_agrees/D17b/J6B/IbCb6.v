(* E24b, IbCb6: dsl.c's inflateBack callbacks ib_in / ib_out on the UBSan image (set 16; table form, AddrU) as SymEx2
   runs (msteps), for inflateBack's walk.  The model: DslSpec/ZArmsGen.ib_in / ib_out over the ctx cells of
   DU/Zi/ZiBackStmtDU.ibctx_cells (in @0, in_n @8, served @12, total @16, calls @24, stopped @32, pad @36, h @40).
              wrote ib_in_run and ib_out_trip (10-29);         the rest of ib_out (head, loop, tail, ib_out_run). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require SymExec.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; mlia]; destruct (Z.ltb_spec b 1); [exfalso| discriminate];
      first [ mlia
            | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
                pose proof (Z.lxor_nonneg o k) as HN; assert (HE : o = k) by (apply Z.lxor_eq; mlia); clear H0 HN; mlia end ]
  | |- Z.lxor 1 (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec b 1); [exfalso; first [mlia | rewrite ?Z.lxor_m1_r in *; unfold Z.lnot in *; mlia] | discriminate]
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Lemma land7_mod8 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_in(ctx = cp, &next = np): served once; the memory after the call *)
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
  cell s6u_segs M cp 8 inp -> cell s6u_segs M (cp + 8) 4 (zlength bs) ->
  cell s6u_segs M (cp + 12) 4 (if served then 1 else 0) ->
  (forall x : word, cp + 12 <= bv_unsigned x < cp + 16 -> M x <> None) ->
  (forall x : word, np <= bv_unsigned x < np + 8 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw AddrU.f_ib_in) M s6u_rom) (mkst R' ra (ibin_mem M cp np inp served bs) s6u_rom)
    /\ getr R' 10 = zw (zlength (snd (ZArmsGen.ib_in (served, bs))))
    /\ (forall k, reg_in k [10; 12; 13]%bv = false -> getr R' k = getr R k).
Proof.
  intros M R cp np inp served bs ra H10 H11 H1 HRA Hcp0 Hcpa Hcp1 Hnp0 Hnpa Hnp1 Hinp Hbs C0 C8 C12 W12 WN.
  subst ra. symex_pc_lit.
  assert (BL0 : 0 <= zlength bs) by (unfold zlength; lia).
  assert (Hc7 : Z.land cp 7 = 0) by (rewrite land7_mod8 by lia; exact Hcpa).
  assert (Hn7 : Z.land np 7 = 0) by (rewrite land7_mod8 by lia; exact Hnpa).
  destruct served.
  - symex s6u_segs (CFG [] [] [EVar 1%nat] [] []) 30%nat [false; false; false] [RVal (ELit 1)]
      [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [cp; np] NoVals F0 F0'
      (mkst R (zw AddrU.f_ib_in) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.
    exists R'. split; [cbn [ibin_mem]; exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
  - destruct bs as [|b0 bs'].
    + change (zlength (@nil Z)) with 0 in C8.
      symex s6u_segs (CFG [] [] [EVar 1%nat] [] []) 30%nat [false; false; true; true] [RVal (ELit 0); RVal (ELit 0)]
        [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [cp; np] NoVals F0 F0'
        (mkst R (zw AddrU.f_ib_in) M s6u_rom) R' HR Hfr Hms.
      all: try side. all: try mlia.
      exists R'. split; [cbn [ibin_mem]; exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
    + assert (BLc : 0 < zlength (b0 :: bs')) by (unfold zlength; cbn [length]; lia).
      symex s6u_segs (CFG [] [] [EVar 1%nat] [] []) 30%nat [false; false; true; false; false; false]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
        [(10, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^64)] NoRegions
        [cp; np; zlength (b0 :: bs'); inp] NoVals F0 F0'
        (mkst R (zw AddrU.f_ib_in) M s6u_rom) R' HR Hfr Hms.
      all: try side. all: try mlia.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_IN3" G end.
      exists R'. split; [cbn [ibin_mem]; exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
Qed.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_out(ctx = cp, buf = p, len): calls++; the FNV fold of buf into h (kept in the ctx at cp + 40); total += len;
    stopped := 1 and answer 1 iff total > IB_OUT_MAX.  Head, one trip of the fold, the loop, the tail. *)
Definition ibo_C : cfg := CFG [] [] [EVar 1%nat] [addr! (AddrU.f_ib_out + 0x3c); addr! (AddrU.f_ib_out + 0x74)] [].

(* the machine stores h * prime unreduced; its 8 bytes are fnv_step's *)
Lemma fnv_le8 : forall h b, Z_to_le_bytes 8 (DslBytes.fnv_step h b) = Z_to_le_bytes 8 (Z.lxor h b * 1099511628211).
Proof.
  intros h b. rewrite <- (SymExec.Z_to_le_bytes_mod 8 (DslBytes.fnv_step h b)), <- (SymExec.Z_to_le_bytes_mod 8 (Z.lxor h b * _)).
  change (8 * Z.of_nat 8) with 64. rewrite DslBytes.fnv_step_spec. change DslBytes.two64 with (2 ^ 64).
  change DslBytes.fnv_prime with 1099511628211. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma ib_out_trip : forall (M : word -> option byte) (R : bvmap 5 word) (cp p i k h b : Z),
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw k -> getr R 14 = zw 1 -> getr R 15 = zw DslBytes.fnv_prime ->
  getr R 16 = zw (p + i) -> getr R 17 = zw (p + i) ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> 0 <= i -> p + i < 2 ^ 63 -> 1 <= k < 2 ^ 31 ->
  0 <= h < 2 ^ 64 -> 0 <= b < 256 ->
  cell s6u_segs M (cp + 40) 8 h -> cell s6u_segs M (p + i) 1 b ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R ((waddr! (AddrU.f_ib_out + 0x3c)) : word) M s6u_rom)
                (mkst R' (if k =? 1 then ((waddr! (AddrU.f_ib_out + 0x74)) : word) else ((waddr! (AddrU.f_ib_out + 0x3c)) : word))
                      (wbytes M (zw (cp + 40)) (Z_to_le_bytes 8 (DslBytes.fnv_step h b))) s6u_rom)
    /\ getr R' 12 = zw (k - 1) /\ getr R' 16 = zw (p + i + 1) /\ getr R' 17 = zw (p + i + 1)
    /\ (forall q, reg_in q [5; 6; 12; 16; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp p i k h b H10 H11 H12 H14 H15 H16 H17 Hcp0 Hcpa Hcp1 Hp0 Hi0 Hpi Hk Hh Hb Ch Cb W40.
  destruct (Z.eqb_spec k 1) as [K1|K1].
  - symex s6u_segs ibo_C 20%nat [false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 34%nat); (14, ELit 1); (15, ELit DslBytes.fnv_prime);
       (16, EAdd (EVar 33%nat) (EVar 35%nat)); (17, EAdd (EVar 33%nat) (EVar 35%nat))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 256)] NoRegions
      [cp; p; k; i; h; b] NoVals F0 F0'
      (mkst R ((waddr! (AddrU.f_ib_out + 0x3c)) : word) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.

    exists R'. split; [rewrite fnv_le8; exact Hms|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap64_small by lia; lia|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
  - symex s6u_segs ibo_C 20%nat [false; false; false; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 34%nat); (14, ELit 1); (15, ELit DslBytes.fnv_prime);
       (16, EAdd (EVar 33%nat) (EVar 35%nat)); (17, EAdd (EVar 33%nat) (EVar 35%nat))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 256)] NoRegions
      [cp; p; k; i; h; b] NoVals F0 F0'
      (mkst R ((waddr! (AddrU.f_ib_out + 0x3c)) : word) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.

    exists R'. split; [rewrite fnv_le8; exact Hms|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap64_small by lia; lia|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
Qed.

(** ib_out's head (       ): the guards, calls++ (at cp + 24), a3 = len << 32; then the fold's loop (len <> 0) or the
    tail (len = 0) *)
Lemma ib_out_head : forall (M : word -> option byte) (R : bvmap 5 word) (cp p n c : Z),
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw n ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p < 2 ^ 63 -> 0 <= n < 2 ^ 31 -> 0 <= c < 2 ^ 62 ->
  cell s6u_segs M (cp + 24) 8 c ->
  (forall x : word, cp + 24 <= bv_unsigned x < cp + 32 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw AddrU.f_ib_out) M s6u_rom)
                (mkst R' (if n =? 0 then ((waddr! (AddrU.f_ib_out + 0x74)) : word) else ((waddr! (AddrU.f_ib_out + 0x3c)) : word))
                      (wbytes M (zw (cp + 24)) (Z_to_le_bytes 8 (c + 1))) s6u_rom)
    /\ getr R' 10 = zw cp /\ getr R' 12 = zw n /\ getr R' 13 = zw (n * 2 ^ 32)
    /\ (n <> 0 -> getr R' 11 = zw p /\ getr R' 14 = zw 1 /\ getr R' 15 = zw DslBytes.fnv_prime
                  /\ getr R' 16 = zw p /\ getr R' 17 = zw p)
    /\ (forall q, reg_in q [12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp p n c H10 H11 H12 Hcp0 Hcpa Hcp1 Hp Hn Hc Cc W24.
  symex_pc_lit.
  assert (Hc7 : Z.land cp 7 = 0) by (rewrite land7_mod8 by lia; exact Hcpa).
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - subst n.
    symex s6u_segs ibo_C 20%nat [false; false; true] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^62); (35%nat, 2^31)] NoRegions
      [cp; p; c; 0] NoVals F0 F0'
      (mkst R (zw AddrU.f_ib_out) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.
    exists R'. split; [exact Hms|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [intros []; reflexivity| fr_weak Hfr].
  - symex s6u_segs ibo_C 20%nat [false; false; false] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^62); (35%nat, 2^31)] NoRegions
      [cp; p; c; n] NoVals F0 F0'
      (mkst R (zw AddrU.f_ib_out) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.
    exists R'. split; [exact Hms|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [| fr_weak Hfr].
    intros _. split; [rewrite (Hfr 11%bv) by reflexivity; exact H11|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; destruct (Z.ltb_spec 0 p); [reflexivity| lia]|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity|].
    symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity.
Qed.

(** the fold's loop (       ): k >= 1 trips over the window bytes at p + i .. p + i + k, h at cp + 40 *)
Lemma ib_out_loop : forall (k : nat) (M : word -> option byte) (R : bvmap 5 word) (cp p i h : Z) (win : arr),
  (1 <= k)%nat ->
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw (Z.of_nat k) -> getr R 14 = zw 1 ->
  getr R 15 = zw DslBytes.fnv_prime -> getr R 16 = zw (p + i) -> getr R 17 = zw (p + i) ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> 0 <= i -> p + i + Z.of_nat k < 2 ^ 63 -> Z.of_nat k < 2 ^ 31 ->
  0 <= h < 2 ^ 64 -> (forall j, 0 <= j < Z.of_nat k -> 0 <= arr_get win (i + j) < 256) ->
  cell s6u_segs M (cp + 40) 8 h -> cells s6u_segs M (p + i) 1 1 (Z.of_nat k) (fun j => arr_get win (i + j)) ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  (p + i + Z.of_nat k <= cp + 40 \/ cp + 48 <= p + i) ->
  exists R' M', msteps s6u_segs (mkst R ((waddr! (AddrU.f_ib_out + 0x3c)) : word) M s6u_rom)
                   (mkst R' ((waddr! (AddrU.f_ib_out + 0x74)) : word) M' s6u_rom)
    /\ cell s6u_segs M' (cp + 40) 8 (DslBytes.fnv_fold h (arr_slice_nat win i k))
    /\ (forall q, reg_in q [5; 6; 12; 16; 17]%bv = false -> getr R' q = getr R q)
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  induction k as [|k IH]; intros M R cp p i h win Hk H10 H11 H12 H14 H15 H16 H17 Hcp0 Hcpa Hcp1 Hp0 Hi0 Hpi Hkb Hh Hwin
    Ch Cb W40 Hdj; [lia|].
  assert (Cb0 : cell s6u_segs M (p + i) 1 (arr_get win i)).
  { pose proof (Cb 0 ltac:(lia)) as C. cbv beta in C. rewrite Z.mul_0_r, !Z.add_0_r in C. exact C. }
  pose proof (Hwin 0 ltac:(lia)) as Hb. rewrite Z.add_0_r in Hb.
  destruct (ib_out_trip M R cp p i (Z.of_nat (S k)) h (arr_get win i) H10 H11 H12 H14 H15 H16 H17 Hcp0 Hcpa Hcp1 Hp0 Hi0
              ltac:(lia) ltac:(lia) Hh Hb Ch Cb0 W40) as (R1 & MS1 & R1_12 & R1_16 & R1_17 & FR1).
  set (M1 := wbytes M (zw (cp + 40)) (Z_to_le_bytes 8 (DslBytes.fnv_step h (arr_get win i)))) in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (apply wbytes_grows).
  assert (O1 : forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M1 x = M x).
  { intros x Hx. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
  destruct k as [|k'].
  - (* the last trip *)
    change (Z.of_nat 1 =? 1) with true in MS1. cbv iota in MS1.
    exists R1, M1. split; [exact MS1|].
    split.
    { cbn [arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left]. subst M1. apply cell_write_same; lia. }
    split; [exact FR1|]. split; [exact G1| exact O1].
  - (* more trips: the IH from p + (i + 1) *)
    replace (Z.of_nat (S (S k')) =? 1) with false in MS1 by (symmetry; apply Z.eqb_neq; lia). cbv iota in MS1.
    assert (Hh1 : 0 <= DslBytes.fnv_step h (arr_get win i) < 2 ^ 64).
    { rewrite DslBytes.fnv_step_spec. change DslBytes.two64 with (2 ^ 64). apply Z.mod_pos_bound. lia. }
    destruct (IH M1 R1 cp p (i + 1) (DslBytes.fnv_step h (arr_get win i)) win ltac:(lia)
                ltac:(rewrite (FR1 10%bv) by reflexivity; exact H10) ltac:(rewrite (FR1 11%bv) by reflexivity; exact H11)
                ltac:(rewrite R1_12; f_equal; lia)
                ltac:(rewrite (FR1 14%bv) by reflexivity; exact H14) ltac:(rewrite (FR1 15%bv) by reflexivity; exact H15)
                ltac:(rewrite R1_16; f_equal; lia) ltac:(rewrite R1_17; f_equal; lia)
                Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) ltac:(lia) ltac:(lia) Hh1
                ltac:(intros j Hj; replace (i + 1 + j) with (i + (j + 1)) by lia; apply Hwin; lia)
                ltac:(subst M1; apply cell_write_same; lia)
                ltac:(intros j Hj; cbv beta;
                      replace (p + (i + 1) + 1 * j) with (p + i + 1 * (j + 1)) by lia;
                      replace (i + 1 + j) with (i + (j + 1)) by lia;
                      subst M1; apply cell_write_other; [apply (Cb (j + 1)); lia| lia| lia| lia|
                        rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                ltac:(intros x Hx; apply G1, W40, Hx) ltac:(lia))
      as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
    exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
    split.
    { replace (arr_slice_nat win i (S (S k'))) with (arr_get win i :: arr_slice_nat win (i + 1) (S k')) by reflexivity.
      unfold DslBytes.fnv_fold in *. cbn [fold_left]. exact C2. }
    split.
    { intros q Hq. rewrite (FR2 q Hq). apply FR1.
      revert Hq. clear. destruct q; cbn; intros H; exact H. }
    split; [intros x Hx; apply G2, G1, Hx|].
    intros x Hx. rewrite (O2 x Hx). apply O1, Hx.
Qed.

(** ib_out's tail (       ): total += len (at cp + 16); stop iff the total passes IB_OUT_MAX, and then stopped := 1
    (at cp + 32); a0 = stop *)
Definition ibo_tail_mem (M : word -> option byte) (cp t' : Z) : word -> option byte :=
  let M1 := wbytes M (zw (cp + 16)) (Z_to_le_bytes 8 t') in
  if DslZlib.IB_OUT_MAX <? t' then wbytes M1 (zw (cp + 32)) (Z_to_le_bytes 4 1) else M1.

Lemma ib_out_tail : forall (M : word -> option byte) (R : bvmap 5 word) (cp n t : Z) (ra : word),
  getr R 10 = zw cp -> getr R 13 = zw (n * 2 ^ 32) -> getr R 1 = ra -> ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 <= n < 2 ^ 31 -> 0 <= t <= DslZlib.IB_OUT_MAX ->
  cell s6u_segs M (cp + 16) 8 t ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 24 -> M x <> None) ->
  (forall x : word, cp + 32 <= bv_unsigned x < cp + 36 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R ((waddr! (AddrU.f_ib_out + 0x74)) : word) M s6u_rom)
                (mkst R' ra (ibo_tail_mem M cp (t + n)) s6u_rom)
    /\ getr R' 10 = zw (if DslZlib.IB_OUT_MAX <? t + n then 1 else 0)
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R cp n t ra H10 H13 H1 HRA Hcp0 Hcpa Hcp1 Hn Ht Ct W16 W32.
  subst ra. symex_pc_lit. unfold ibo_tail_mem. unfold DslZlib.IB_OUT_MAX in *.
  destruct (Z.ltb_spec 262144 (t + n)) as [ST|ST].
  - symex s6u_segs ibo_C 20%nat [false] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (13, EShl (EVar 35%nat) 32)]
      [(32%nat, 2^63); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; 0; t; n] NoVals F0 F0'
      (mkst R ((waddr! (AddrU.f_ib_out + 0x74)) : word) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
  - symex s6u_segs ibo_C 20%nat [true] [RVal (EVar 34%nat)]
      [(10, EVar 32%nat); (13, EShl (EVar 35%nat) 32)]
      [(32%nat, 2^63); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; 0; t; n] NoVals F0 F0'
      (mkst R ((waddr! (AddrU.f_ib_out + 0x74)) : word) M s6u_rom) R' HR Hfr Hms.
    all: try side. all: guards.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
Qed.

Local Lemma agree_out1 : forall (M M' : word -> option byte) a n,
  (forall x : word, ~ (a <= bv_unsigned x < a + n) -> M' x = M x) -> agree_out [(a, n)] M M'.
Proof. intros M M' a n H x Hx. apply H. intros Hin. apply Hx. left. exact Hin. Qed.
Local Lemma disj1 : forall a n b w, (b + w <= a \/ a + n <= b) -> disj_franges [(a, n)] b w.
Proof. intros a n b w Hd x Hx [Hin|[]]. lia. Qed.

(** ib_out(ctx = cp, buf = the window at p, len = n) (       ): ZArmsGen.ib_out over arr_slice win 0 n, the ctx's
    four counters (total @16, calls @24, stopped @32, h @40) as cells; the pad at cp + 36 is not touched *)
Lemma ib_out_run : forall (M : word -> option byte) (R : bvmap 5 word) (cp p n : Z) (win : arr) (oc : ZArmsGen.ib_outst)
                          (ra : word),
  getr R 10 = zw cp -> getr R 11 = zw p -> getr R 12 = zw n -> getr R 1 = ra -> ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 63 -> 0 < p -> p + n < 2 ^ 63 -> 0 <= n < 2 ^ 31 ->
  0 <= ZArmsGen.ibo_total oc <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls oc < 2 ^ 62 ->
  0 <= ZArmsGen.ibo_h oc < 2 ^ 64 -> (forall j, 0 <= j < n -> 0 <= arr_get win j < 256) ->
  cell s6u_segs M (cp + 16) 8 (ZArmsGen.ibo_total oc) -> cell s6u_segs M (cp + 24) 8 (ZArmsGen.ibo_calls oc) ->
  cell s6u_segs M (cp + 32) 4 (ZArmsGen.ibo_stopped oc) -> cell s6u_segs M (cp + 40) 8 (ZArmsGen.ibo_h oc) ->
  cells s6u_segs M p 1 1 n (arr_get win) ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  (p + n <= cp + 16 \/ cp + 48 <= p) ->
  let r := ZArmsGen.ib_out oc (arr_slice win 0 n) in
  exists R' M', msteps s6u_segs (mkst R (zw AddrU.f_ib_out) M s6u_rom) (mkst R' ra M' s6u_rom)
    /\ getr R' 10 = zw (if snd r then 1 else 0)
    /\ (forall q, reg_in q [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q)
    /\ cell s6u_segs M' (cp + 16) 8 (ZArmsGen.ibo_total (fst r)) /\ cell s6u_segs M' (cp + 24) 8 (ZArmsGen.ibo_calls (fst r))
    /\ cell s6u_segs M' (cp + 32) 4 (ZArmsGen.ibo_stopped (fst r)) /\ cell s6u_segs M' (cp + 40) 8 (ZArmsGen.ibo_h (fst r))
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (cp + 16 <= bv_unsigned x < cp + 36) -> ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  intros M R cp p n win oc ra H10 H11 H12 H1 HRA Hcp0 Hcpa Hcp1 Hp0 Hpn Hn Hto Hca Hh Hwin Ct Cc Cs Ch Cb W Hdj r.
  set (t := ZArmsGen.ibo_total oc) in *. set (c := ZArmsGen.ibo_calls oc) in *.
  set (s := ZArmsGen.ibo_stopped oc) in *. set (h := ZArmsGen.ibo_h oc) in *.
  (* ib_out's zlength is Spec.Prelim's *)
  assert (LEN : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n) = n).
  { change (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n)) with (zlength (arr_slice win 0 n)).
    rewrite arr_slice_length. lia. }
  destruct (ib_out_head M R cp p n c H10 H11 H12 Hcp0 Hcpa Hcp1 ltac:(lia) Hn ltac:(lia) Cc
              ltac:(intros x Hx; apply W; lia)) as (R1 & MS1 & R1_10 & R1_12 & R1_13 & R1_N & FR1).
  set (M1 := wbytes M (zw (cp + 24)) (Z_to_le_bytes 8 (c + 1))) in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (apply wbytes_grows).
  assert (O1 : forall x : word, ~ (cp + 24 <= bv_unsigned x < cp + 32) -> M1 x = M x).
  { intros x Hx. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
  assert (Cc1 : cell s6u_segs M1 (cp + 24) 8 (c + 1)) by (subst M1; apply cell_write_same; lia).
  assert (Ct1 : cell s6u_segs M1 (cp + 16) 8 t)
    by (subst M1; apply cell_write_other; [exact Ct| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]).
  (* the fold: M2 at the tail's entry, with h2 at cp + 40 *)
  assert (FOLD : exists R2 M2, msteps s6u_segs (mkst R1 (if n =? 0 then ((waddr! (AddrU.f_ib_out + 0x74)) : word)
                                                          else ((waddr! (AddrU.f_ib_out + 0x3c)) : word)) M1 s6u_rom)
                                 (mkst R2 ((waddr! (AddrU.f_ib_out + 0x74)) : word) M2 s6u_rom)
                   /\ cell s6u_segs M2 (cp + 40) 8 (DslBytes.fnv_fold h (arr_slice win 0 n))
                   /\ (forall q, reg_in q [5; 6; 12; 16; 17]%bv = false -> getr R2 q = getr R1 q)
                   /\ (forall x : word, M1 x <> None -> M2 x <> None)
                   /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M2 x = M1 x)).
  { destruct (Z.eqb_spec n 0) as [N0|N0].
    - exists R1, M1. split; [apply mst_refl|].
      split.
      { subst n. unfold arr_slice. cbn [Z.to_nat arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left].
        subst M1. apply cell_write_other; [exact Ch| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]. }
      split; [intros; reflexivity|]. split; [intros x Hx; exact Hx| intros; reflexivity].
    - destruct (R1_N N0) as (R1_11 & R1_14 & R1_15 & R1_16 & R1_17).
      destruct (ib_out_loop (Z.to_nat n) M1 R1 cp p 0 h win ltac:(lia) R1_10 R1_11 ltac:(rewrite R1_12; f_equal; lia)
                  R1_14 R1_15 ltac:(rewrite R1_16; f_equal; lia) ltac:(rewrite R1_17; f_equal; lia)
                  Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) ltac:(lia) ltac:(lia) Hh
                  ltac:(intros j Hj; rewrite Z.add_0_l; apply Hwin; lia)
                  ltac:(subst M1; apply cell_write_other; [exact Ch| lia| lia| lia|
                                                         rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                  ltac:(intros j Hj; cbv beta; rewrite Z.add_0_r, Z.add_0_l; subst M1;
                        apply cell_write_other; [apply Cb; lia| lia| lia| lia|
                                                 rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                  ltac:(intros x Hx; apply G1, W; lia) ltac:(lia))
        as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
      exists R2, M2. split; [exact MS2|]. split; [exact C2|]. split; [exact FR2|]. split; [exact G2| exact O2]. }
  destruct FOLD as (R2 & M2 & MS2 & Ch2 & FR2 & G2 & O2).
  assert (A2 : agree_out [(cp + 40, 8)] M1 M2) by (apply agree_out1; intros x Hx; apply O2; lia).
  destruct (ib_out_tail M2 R2 cp n t ra
              ltac:(rewrite (FR2 10%bv) by reflexivity; exact R1_10) ltac:(rewrite (FR2 13%bv) by reflexivity; exact R1_13)
              ltac:(rewrite (FR2 1%bv), (FR1 1%bv) by reflexivity; exact H1) HRA Hcp0 Hcpa Hcp1 Hn Hto
              ltac:(apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Ct1])
              ltac:(intros x Hx; apply G2, G1, W; lia) ltac:(intros x Hx; apply G2, G1, W; lia))
    as (R3 & MS3 & R3_10 & FR3).
  set (M3 := ibo_tail_mem M2 cp (t + n)) in *.
  (* the counters after the call *)
  assert (Cc2 : cell s6u_segs M2 (cp + 24) 8 (c + 1))
    by (apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Cc1]).
  assert (Cs2 : cell s6u_segs M2 (cp + 32) 4 s).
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
  exists R3, M3. split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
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
