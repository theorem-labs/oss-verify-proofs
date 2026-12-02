(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Ll3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, arm LENLENS (       ,           ): the zero fill on the set-16 dsl ASan image, footprint form.
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   From the order loop's end (+0x13c4: a6 := ncode) or the arm's entry (+0x13c8, a6 = have): the frame slots 192 /
   176 / 88 / 408 / 72 (&lencode, &lenbits, &next, lens, codes) into a0 / a4 / a3 / t2 / t3; a6 >= 19 skips the fill
   (+0x148c); else the fill's head +0x1408 with a0 = t0 = &order[a6], a7 = a6 + 1, a2 = 2^32 - 1. A trip: order[i]'s
   shadow byte (the table's last granule is partial), order[i] read from the image, lens[order[i]] := 0 (its shadow
   byte checked), a0 / t0 += 2, a1 = a7 & a2, a7 += 1; back to the head (a1 <> 19) or to +0x1474: have := 19 (its
   shadow byte through s5, t1 = &have), a0 := &lencode, on to +0x148c. The J6BA twins are IbA_Tab5a / Tab6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* the code points: the fill's head, its end, the CODES call site *)
Definition izf_H : Z := (addr! (AddrA.f_inflate + 0x14a4)).
Definition izf_E : Z := (addr! (AddrA.f_inflate + 0x1510)).
(* zlib 1.4 (                 ): +0x152c (the skip's bltu target and the end's fall-through: `srl a2,a3,0x3`), read off
   the 1.4 code (1.3.1's +0x148c); S4's pass had left +0x1544. In the 1.4 fill: t2 keeps S + 168 from the arm's entry
   (no reload), a7 walks the order table (1.3.1: t0), a4 counts i + 1 (1.3.1: a7), t0 = S + 1384 (1.3.1: t3), and the
   fill loads frames 192 (S + 128), 184 (S + 120), 96 (S + 160) and 80 (S + 1384). *)
Definition izf_C : Z := (addr! (AddrA.f_inflate + 0x152c)).
Definition izfZ_C : cfg := CFG [] [] [] [ill_Z] [].
Definition izfHC_C : cfg := CFG [] [] [] [izf_H; izf_C] [].
Definition izfHE_C : cfg := CFG [] [] [] [izf_H; izf_E] [].
Definition izfC_C : cfg := CFG [] [] [] [izf_C] [].

(** the order loop's end: a6 := a3 *)
Lemma izf_x : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (nc : Z),
  getr R 13 = zw nc -> 0 <= nc < 2 ^ 32 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ill_X) M s6a_rom) (mkst R' (zw ill_Z) M s6a_rom)
    /\ getr R' 16 = zw nc /\ (forall q, reg_in q [16]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R nc H13 Hnc. unfold ill_X, ill_Z.
  symexF s6a_segs izfZ_C 10%nat (@nil bool) (@nil (option expr)) [(13, EVar 32%nat)] [(32%nat, 2^32)]
    NoRegions [nc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x1464))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZX" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Section Go.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S i : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H16 : getr R 16 = zw i.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hi : 0 <= i <= 19.
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  (* 1.4: in 1.3.1's C176 (S + 136) place, frame 192 = S + 128 (loaded into a0, dead on the fill path); in C408's
     place, t2 = S + 168 *)
  Hypothesis C176 : cell s6a_segs M (FA + 192) 8 (S + 128).
  Hypothesis C88 : cell s6a_segs M (FA + 96) 8 (S + 160).
  Hypothesis C408 : getr R 7 = zw (S + 168).
  Hypothesis C72 : cell s6a_segs M (FA + 80) 8 (S + 1384).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  (** i < 19: to the fill's head (1.4: a0 = a7 = &order[i], a4 = i + 1, a2 = 2^32 - 1, t2 = S + 168, t0 = S + 1384,
      a3 = S + 160, a1 = S + 120) *)
  Lemma izf_go : i < 19 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_Z) M s6a_rom) (mkst R' (zw izf_H) M s6a_rom)
      /\ getr R' 10 = zw (IA_ORD + 2 * i) /\ getr R' 17 = zw (IA_ORD + 2 * i) /\ getr R' 14 = zw (i + 1)
      /\ getr R' 12 = zw (2 ^ 32 - 1) /\ getr R' 7 = zw (S + 168) /\ getr R' 5 = zw (S + 1384)
      /\ getr R' 13 = zw (S + 160) /\ getr R' 11 = zw (S + 120)
      /\ (forall q, reg_in q [5; 10; 11; 12; 13; 14; 17]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. unfold ill_Z, izf_H, IA_ORD.
    symexF s6a_segs izfHC_C 30%nat [false]
      [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (16, EVar 33%nat); (7, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 20); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; i; S + 120; S + 128; S + 160; S + 168; S + 1384] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1468))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZGO" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZGO" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; rewrite ?zalu_sll_small by nia;
                                 rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G10-ZGO" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; rewrite ?zalu_sll_small by nia;
                                 rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G17-ZGO" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G14-ZGO" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A;
            first [reflexivity | match goal with |- ?G => idtac "G12-ZGO" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  (** i = 19: no fill, on to the CODES call site *)
  (* 1.4: at izf_C, a0 = S + 128 and a1 = S + 120 (1.3.1: a0 = S + 120), t2 = S + 168, t0 = S + 1384, a3 = S + 160 *)
  Lemma izf_skip : i = 19 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_Z) M s6a_rom) (mkst R' (zw izf_C) M s6a_rom)
      /\ getr R' 10 = zw (S + 128) /\ getr R' 7 = zw (S + 168) /\ getr R' 5 = zw (S + 1384)
      /\ getr R' 13 = zw (S + 160) /\ getr R' 11 = zw (S + 120)
      /\ (forall q, reg_in q [5; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Heq. unfold ill_Z, izf_C.
    symexF s6a_segs izfHC_C 30%nat [true]
      [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (16, EVar 33%nat); (7, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 20); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; i; S + 120; S + 128; S + 160; S + 168; S + 1384] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1468))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZSK" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Go.

(** a trip of the fill *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (S i : Z).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw (IA_ORD + 2 * i).
  (* 1.4: a7 walks the order table (1.3.1: t0), a4 counts (1.3.1: a7), t2 = S + 168 *)
  Hypothesis H5 : getr R 17 = zw (IA_ORD + 2 * i).
  Hypothesis H17 : getr R 14 = zw (i + 1).
  Hypothesis H12 : getr R 12 = zw (2 ^ 32 - 1).
  Hypothesis H7 : getr R 7 = zw (S + 168).
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HSi : AddrA.img_hi <= S.
  Hypothesis Hi : 0 <= i < 19.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmO : LayoutA.amem_rng IA_ORD 38.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zo : shz s6a_segs M IA_ORD 38.
  Hypothesis RC : roda_clear M.
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : rng RNG (addr! AddrA.d_inflate__order) 38.
  Hypothesis FpOs : rng RNG ((addr! AddrA.d_inflate__order) / 2 ^ 3 + 2147450880) 5.

  Lemma land32_small : forall x, 0 <= x < 2 ^ 32 -> Z.land x 4294967295 = x.
  Proof.
    intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
  Qed.

  Local Ltac pre :=
    unfold SHB in H25; unfold IA_ORD in *; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range ((addr! AddrA.d_inflate__order) + 2 * i) ltac:(lia)) as RO;
    pose proof (ia_shadow_of_range (S + 168 + arr_get order_a i * 2 ^ 1)
                  ltac:(pose proof (ia_order_range i Hi); lia)) as RL;
    rewrite shadow_of_div in RO, RL; unfold SHB in RO, RL;
    pose proof (ia_order_range i Hi) as Hov;
    pose proof (land32_small (i + 1) ltac:(lia)) as LA.

  Local Ltac order_rd :=
    match goal with
    | |- exists bs, rdn _ _ (zw ?a) 2 = Some bs /\ _ = _ =>
        apply (ia_order_read M a i _ RC); [lia | unfold IA_ORD; lia | reflexivity]
    end.

  Lemma ia_order_shadow_i : exists k, 0 <= k < 8 /\ (k = 0 \/ (IA_ORD + 2 * i) mod 2 ^ 3 + 1 < k)
    /\ exists bs, rdn s6a_segs M (zw ((IA_ORD + 2 * i) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
  Proof.
    pose proof (iaorder_gran i Hi) as (G1 & G2).
    destruct (sh_byte s6a_segs M IA_ORD 38 (IA_ORD + 2 * i + 1) Zo ltac:(unfold IA_ORD; lia) ltac:(lia)
                ltac:(unfold IA_ORD; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    exists k. split; [exact Hk|]. split.
    - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
    - rewrite <- G1. exact Rk.
  Qed.



  Lemma izf_trip : forall (cont : bool), cont = negb (i + 1 =? 19) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw izf_H) M s6a_rom)
                  (mkst R' (zw (if cont then izf_H else izf_E))
                        (wbytes M (zw (S + 168 + arr_get order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)) s6a_rom)
      /\ getr R' 10 = zw (IA_ORD + 2 * (i + 1)) /\ getr R' 17 = zw (IA_ORD + 2 * (i + 1)) /\ getr R' 14 = zw (i + 2)
      /\ (forall q, reg_in q [10; 11; 14; 15; 17]%bv = false -> getr R' q = getr R q).
  Proof.
    intros cont Hc. destruct ia_order_shadow_i as (k & Hk & Hok & Rk'). pre. unfold izf_H, izf_E.
    destruct (Z.eq_dec k 0) as [-> | Hk0]; [| destruct Hok as [Hk00 | Hslow]; [contradiction|]];
      [| unfold IA_ORD in Hslow, Rk';
         assert (Hland : Z.land ((addr! AddrA.d_inflate__order) + 2 * i) 7 + 1 < k) by (rewrite land7_mod by lia; exact Hslow)];
      destruct cont; (assert (Hc' : i + 1 <> 19 \/ i + 1 = 19) by lia);
      [ assert (Hn : i + 1 <> 19) by (destruct (Z.eqb_spec (i + 1) 19); [discriminate Hc | exact n])
      | assert (Hn : i + 1 = 19) by (destruct (Z.eqb_spec (i + 1) 19); [exact e | discriminate Hc])
      | assert (Hn : i + 1 <> 19) by (destruct (Z.eqb_spec (i + 1) 19); [discriminate Hc | exact n])
      | assert (Hn : i + 1 = 19) by (destruct (Z.eqb_spec (i + 1) 19); [exact e | discriminate Hc]) ].
    - symexF s6a_segs izfHE_C 40%nat [false; false; true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
        [(21, ELit 2147450880); (10, EVar 32%nat); (17, EVar 32%nat); (14, EVar 33%nat); (12, ELit 4294967295);
         (7, EVar 34%nat)]
        [(32%nat, 2^48); (33%nat, 20); (34%nat, 2^48); (35%nat, 19); (36%nat, 8)]
        NoRegions [(addr! AddrA.d_inflate__order) + 2 * i; i + 1; S + 168; arr_get order_a i; 0] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x14a4))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT00" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT00" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
    - symexF s6a_segs izfHE_C 40%nat [false; false; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
        [(21, ELit 2147450880); (10, EVar 32%nat); (17, EVar 32%nat); (14, EVar 33%nat); (12, ELit 4294967295);
         (7, EVar 34%nat)]
        [(32%nat, 2^48); (33%nat, 20); (34%nat, 2^48); (35%nat, 19); (36%nat, 8)]
        NoRegions [(addr! AddrA.d_inflate__order) + 2 * i; i + 1; S + 168; arr_get order_a i; 0] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x14a4))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT01" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT01" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
    - symexF s6a_segs izfHE_C 40%nat [true; true; false; true] [RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(21, ELit 2147450880); (10, EVar 32%nat); (17, EVar 32%nat); (14, EVar 33%nat); (12, ELit 4294967295);
         (7, EVar 34%nat)]
        [(32%nat, 2^48); (33%nat, 20); (34%nat, 2^48); (35%nat, 19); (36%nat, 8)]
        NoRegions [(addr! AddrA.d_inflate__order) + 2 * i; i + 1; S + 168; arr_get order_a i; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x14a4))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT10" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT10" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
    - symexF s6a_segs izfHE_C 40%nat [true; true; false; false] [RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(21, ELit 2147450880); (10, EVar 32%nat); (17, EVar 32%nat); (14, EVar 33%nat); (12, ELit 4294967295);
         (7, EVar 34%nat)]
        [(32%nat, 2^48); (33%nat, 20); (34%nat, 2^48); (35%nat, 19); (36%nat, 8)]
        NoRegions [(addr! AddrA.d_inflate__order) + 2 * i; i + 1; S + 168; arr_get order_a i; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x14a4))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT11" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT11" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
  Qed.
End Trip.

(** the fill's end: have := 19, a0 := &lencode, on to the CODES call site *)
(* zlib 1.4 (      ): the shadow pointer is s7 (x23); after have := 19 the end loads a1 = S + 120 (frame 184) and
   a0 = S + 128 (frame 192), as the skip path does, so izf_C has the same registers on both ways in *)
Lemma izf_end : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S : Z),
  getr R 9 = zw FA -> getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 6 = zw (S + 156) ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> (S + 7176 <= FA \/ FA + 640 <= S) ->
  LayoutA.amem_rng S 7176 -> shz0 s6a_segs M S 7176 -> cell s6a_segs M (FA + 184) 8 (S + 120) ->
  cell s6a_segs M (FA + 192) 8 (S + 128) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  rng RNG FA 640 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw izf_E) M s6a_rom)
               (mkst R' (zw izf_C) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 19)) s6a_rom)
    /\ getr R' 10 = zw (S + 128) /\ getr R' 11 = zw (S + 120)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S H9 H21 H6 HFA HS HSa DS AmS Zs C192 C192b WS FpF FpS FpSs. unfold izf_E, izf_C.
  pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140. rewrite shadow_of_div in R140. unfold SHB in R140.
  symexF s6a_segs izfC_C 20%nat [true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (6, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48)]
    NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; S + 120; S + 128] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x1510))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZEND" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZEND" T end; fail]|].
  split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.
End FXG.
