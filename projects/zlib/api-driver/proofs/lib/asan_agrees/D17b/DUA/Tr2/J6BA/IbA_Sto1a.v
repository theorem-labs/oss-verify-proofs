(* ZIB_A, arm group Stored (g-residue,           ): the STORED arm's walks on the dsl ASan image up to the copy loop,
   the ASan twins of J6BP/IbA_Stored1p (            arm +0x4bc; NEEDBITS(32) loop head +0x4d8 (s3 = bits), in()'s call
   +0x4e0 and return +0x4f0, the PULLBYTE +0x4fc (next's byte, its shadow checked), the loop test after the byte
   `bltu s3,24`; bits >= 32 at the arm +0x730; the check +0x738). On ASan left is loaded into s6 at the arm, and the
   loop carries bits in s2 and a0.
   zlib 1.4 (unit-d           , read off                                 ): the arm is + 0x490 (`mv s6,a2`: s6 takes
   put from a2; left stays in the frame at FA + 392); bits > 31 jumps to + 0x710 (`and s2,s2,-8`), then the check
   + 0x714; bits <= 31: `and s2,s2,24`, the loop head + 0x4ac (`mv s3,a0`), in() is `jalr s10` with in_desc loaded
   from frame 432 (return + 0x4c0), its refusal jumps to the stub + 0x2750 (`li s5,0; sd zero,0(s7); s8 = s3 = -5;
   ld s6,264(s1)`, then inf_leave), the PULLBYTE + 0x4cc, the loop test `bltu s3,24` at + 0x504. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* the code points: the NEEDBITS(32) loop head, in()'s return, the PULLBYTE, the check *)
Definition sto_H : Z := (addr! (AddrA.f_inflateBack + 0x4ac)).
Definition sto_R : Z := (addr! (AddrA.f_inflateBack + 0x4c0)).
Definition sto_P : Z := (addr! (AddrA.f_inflateBack + 0x4cc)).
Definition sto_E : Z := (addr! (AddrA.f_inflateBack + 0x714)).
(* zlib 1.4: STORED's own copy of the in()-refused stub (the one at pcb_innull, + 0x2720, does not set s6) *)
Definition sto_N : Z := (addr! (AddrA.f_inflateBack + 0x2750)).
Definition isH_C : cfg := CFG [] [] [] [sto_H; sto_E] [].
Definition isP_C : cfg := CFG [] [] [] [sto_P] [].
Definition isI_C : cfg := CFG [] [] [] [AddrA.f_ib_in] [].
Definition isN_C : cfg := CFG [] [] [] [sto_N] [].

Lemma land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

(** BYTEBITS, bits <= 31: s2 = a0 = the rounded bits, s6 = put (from a2; zlib 1.4), to the loop head *)
Lemma sto_bb_small : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA hold bits P : Z),
  getr R 9 = zw FA -> getr R 27 = zw hold -> getr R 18 = zw bits -> getr R 12 = zw P ->
  0 < FA < 2 ^ 59 -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 32 -> 0 <= P < 2 ^ 63 ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm STORED)) M s6a_rom) (mkst R' (zw sto_H) M s6a_rom)
    /\ getr R' 27 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 18 = zw (bits - Z.land bits 7)
    /\ getr R' 10 = zw (bits - Z.land bits 7) /\ getr R' 22 = zw P
    /\ (forall q, reg_in q [10; 18; 22; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA hold bits P H9 H26 H18 H12 HFA Hh Hb HP Rf.
  unfold pcb_arm, sto_H. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symexF s6a_segs isH_C 10%nat [false] (@nil (option expr))
    [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 32); (35%nat, 2^63)] NoRegions [FA; hold; bits; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x490))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBS" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BBS" T end; fail]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** bits >= 32 at the arm: BYTEBITS (s2 &= -8, at + 0x710 on 1.4), s6 = put (from a2), then the check *)
Lemma sto_bb_big : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA hold bits P : Z),
  getr R 9 = zw FA -> getr R 27 = zw hold -> getr R 18 = zw bits -> getr R 12 = zw P ->
  0 < FA < 2 ^ 59 -> 0 <= hold < 2 ^ 64 -> 32 <= bits < 64 -> 0 <= P < 2 ^ 63 ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm STORED)) M s6a_rom) (mkst R' (zw sto_E) M s6a_rom)
    /\ getr R' 27 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 18 = zw (bits - Z.land bits 7)
    /\ getr R' 22 = zw P
    /\ (forall q, reg_in q [10; 18; 22; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA hold bits P H9 H26 H18 H12 HFA Hh Hb HP Rf.
  unfold pcb_arm, sto_E. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symexF s6a_segs isH_C 10%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63)] NoRegions [FA; hold; bits; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x490))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBB" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BBB" T end; fail]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (18%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the loop head, have <> 0: s3 = bits, to the PULLBYTE *)
Lemma sto_hd_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits have : Z),
  getr R 10 = zw bits -> getr R 21 = zw have -> 0 <= bits < 64 -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_H) M s6a_rom) (mkst R' (zw sto_P) M s6a_rom)
    /\ getr R' 19 = zw bits /\ (forall q, reg_in q [19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits have H10 H21 Hb Hhv. unfold sto_H, sto_P. symex_pc_lit.
  symexF s6a_segs isP_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 64); (33%nat, 2^31)] NoRegions [bits; have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4ac))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HDG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HDG" T end; fail]|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the loop head, have = 0: s3 = bits, in(in_desc from frame 432, &next) through s10 (ra = + 0x4c0; zlib 1.4) *)
Lemma sto_hd_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits : Z),
  getr R 9 = zw FA -> getr R 10 = zw bits -> getr R 21 = zw 0 -> getr R 26 = zw AddrA.f_ib_in ->
  getr R 23 = zw (NF + 32) ->
  0 < FA < 2 ^ 59 -> 0 <= bits < 64 -> 0 <= CP < 2 ^ 63 -> 0 < NF < 2 ^ 47 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw sto_R /\ getr R' 19 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 12; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP bits H9 H10 H21 H26 H23 HFA Hb HC HNF C432 Rf. unfold sto_H, sto_R. symex_pc_lit.
  symexF s6a_segs isI_C 20%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (10, EVar 33%nat); (21, ELit 0); (26, ELit AddrA.f_ib_in); (23, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^63); (35%nat, 2^48)]
    NoRegions [FA; bits; CP; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4ac))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HDC" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HDC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned n <> 0: have = n, to the PULLBYTE *)
Lemma sto_ret_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (n : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_R) M s6a_rom) (mkst R' (zw sto_P) M s6a_rom)
    /\ getr R' 21 = zw n /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R n H10 Hn. unfold sto_R, sto_P. symex_pc_lit.
  symexF s6a_segs isP_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [n] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4c0))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RTG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RTG" T end; fail]|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() answered nothing: to STORED's refusal stub (+ 0x2750 on 1.4) *)
Lemma sto_ret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_R) M s6a_rom) (mkst R' (zw sto_N) M s6a_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold sto_R, sto_N. symex_pc_lit.
  symexF s6a_segs isN_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4c0))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RTN" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RTN" T end; fail]|].
  fr_done Hfr.
Qed.

(** the PULLBYTE (next's byte x in a buffer [P, P + L) with shz shadow), bits <= 16: back to the loop head *)
Lemma sto_byte_h : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF x hold bits have b P L : Z),
  getr R 23 = zw (NF + 32) -> getr R 25 = zw SHB -> getr R 27 = zw hold -> getr R 18 = zw bits ->
  getr R 19 = zw bits -> getr R 21 = zw have ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L ->
  LayoutA.amem_rng P L -> LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  shz s6a_segs M P L -> cell s6a_segs M (NF + 32) 8 x -> cell s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  rng RNG (NF + 32) 8 -> rng RNG P L -> rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_P) M s6a_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
    /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF x hold bits have b P L H23 H24 H26 H18 H19 H21 HNF Hh Hb Hhv Hbb HP HL HPL Hx AmP AmN DPN Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in H24. unfold sto_P, sto_H.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - (* zlib 1.4: the reads are next, the shadow byte, the byte; the branches the shadow test, the loop test *)
    symexF s6a_segs isH_C 30%nat [false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
       (21, EVar 35%nat)]
      [(32%nat, 2^48); (33%nat, 2^16); (34%nat, 17); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
      NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4cc))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BH0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BH0" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G26" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs isH_C 30%nat [true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
       (21, EVar 35%nat)]
      [(32%nat, 2^48); (33%nat, 2^16); (34%nat, 17); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
      NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4cc))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BH1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BH1" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G26b" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
Qed.

(** ... the loop's last byte (bits = 24): to the check *)
Lemma sto_byte_e : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF x hold have b P L : Z),
  getr R 23 = zw (NF + 32) -> getr R 25 = zw SHB -> getr R 27 = zw hold -> getr R 18 = zw 24 ->
  getr R 19 = zw 24 -> getr R 21 = zw have ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ 24 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L ->
  LayoutA.amem_rng P L -> LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  shz s6a_segs M P L -> cell s6a_segs M (NF + 32) 8 x -> cell s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  rng RNG (NF + 32) 8 -> rng RNG P L -> rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_P) M s6a_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
    /\ getr R' 27 = zw (hold + b * 2 ^ 24) /\ getr R' 18 = zw 32 /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF x hold have b P L H23 H24 H26 H18 H19 H21 HNF Hh Hhv Hbb HP HL HPL Hx AmP AmN DPN Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in H24. unfold sto_P, sto_E.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - symexF s6a_segs isH_C 30%nat [false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, ELit 24); (19, ELit 24);
       (21, EVar 35%nat)]
      [(32%nat, 2^48); (33%nat, 2^24); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
      NoRegions [NF + 32; hold; 0; have; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4cc))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BE0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BE0" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G26e" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs isH_C 30%nat [true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, ELit 24); (19, ELit 24);
       (21, EVar 35%nat)]
      [(32%nat, 2^48); (33%nat, 2^24); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
      NoRegions [NF + 32; hold; 0; have; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x4cc))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BE1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BE1" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G26f" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
Qed.
End FXG.
