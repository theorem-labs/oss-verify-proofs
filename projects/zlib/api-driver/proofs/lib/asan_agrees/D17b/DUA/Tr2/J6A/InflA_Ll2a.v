(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Ll2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, arm LENLENS (       ,           ): the order loop's body (+0xd4c) on the set-16 dsl ASan image,
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   footprint form. have's shadow byte (through s5) checked, have := a6 (= have + 1) stored, order[have]'s shadow byte
   (the table's last granule is partial: the slow path's `blt` with the entry's first byte), order[have] read from the
   image, lens[order[have]] := BITS(3) (its shadow byte checked; lens through frame 408), DROPBITS(3), a1 / a4 += 2,
   a5 -= 1, a6 += 1; back to the head +0xd0c (a5 <> 0) or on to the zero fill's entry +0x13c4. The J6BA twin is
   IbA_Tab4a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a.
Import ListNotations.
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base (the
   leftmost atom of its sum,          's base17 finding) *)
Local Ltac acc_base A := lazymatch A with ?X + _ => acc_base X | _ => A end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma iaorder_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_ORD 2 2 19 (arr_get order_a).
Proof.
  intros mem HM.
  apply (tab16_cells s6a_segs IA_ORD order_a 19 mem iaorder_chk iaorder_u16); [| unfold IA_ORD; lia | unfold IA_ORD; lia].
  intros x Hx. apply HM. unfold IA_ORD, RODA_LO, RODA_HI in *. lia.
Qed.

Lemma ia_order_read : forall mem (a : Z) i e,
  roda_clear mem -> 0 <= i < 19 -> a = IA_ORD + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn s6a_segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (iaorder_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (ia_order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.

(* an order entry's two bytes share a granule (the table is 8-aligned, the entry 2-aligned) *)
Lemma iaorder_gran : forall i, 0 <= i < 19 -> (IA_ORD + 2 * i + 1) / 2 ^ 3 = (IA_ORD + 2 * i) / 2 ^ 3
  /\ (IA_ORD + 2 * i) mod 2 ^ 3 + 1 = (IA_ORD + 2 * i + 1) mod 2 ^ 3.
Proof.
  intros i Hi. unfold IA_ORD.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [split; reflexivity|]). subst i. split; reflexivity.
Qed.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

Definition ill_X : Z := (addr! (AddrA.f_inflate + 0x1464)).   (* 1.4: the loop's exit `mv a6,a3` before the fill *)
Definition illHX_C : cfg := CFG [] [] [] [ill_H; ill_X] [].

Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits hv nc : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  (* 1.4 (                 ): the shadow pointer of S + 156 is s7 (x23), and the lens base S + 168 is in t2 (x7), not
     reloaded from frame 400 (C408's place below) *)
  Hypothesis H21 : getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H6 : getr R 6 = zw (S + 156).
  Hypothesis H16 : getr R 16 = zw (hv + 1).
  Hypothesis H11 : getr R 11 = zw (IA_ORD + 2 * hv).
  Hypothesis H14 : getr R 14 = zw (IA_ORD + 2 * hv).
  Hypothesis H15 : getr R 15 = zw (nc - hv).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HSi : AddrA.img_hi <= S.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 3 <= bits < 64.
  Hypothesis Hhv : 0 <= hv < 19.
  Hypothesis Hnc : hv < nc <= 19.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmO : LayoutA.amem_rng IA_ORD 38.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zo : shz s6a_segs M IA_ORD 38.
  Hypothesis RC : roda_clear M.
  Hypothesis C408 : getr R 7 = zw (S + 168).
  Hypothesis WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None.
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : rng RNG (addr! AddrA.d_inflate__order) 38.
  Hypothesis FpOs : rng RNG ((addr! AddrA.d_inflate__order) / 2 ^ 3 + 2147450880) 5.

  Local Ltac pre :=
    unfold SHB in H25; unfold IA_ORD in *; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (ia_shadow_of_range ((addr! AddrA.d_inflate__order) + 2 * hv) ltac:(lia)) as RO;
    pose proof (ia_shadow_of_range (S + 168 + arr_get order_a hv * 2 ^ 1)
                  ltac:(pose proof (ia_order_range hv Hhv); lia)) as RL;
    rewrite shadow_of_div in R140, RO, RL; unfold SHB in R140, RO, RL;
    pose proof (ia_order_range hv Hhv) as Hov.

  Local Ltac order_rd :=
    match goal with
    | |- exists bs, rdn _ _ (zw ?a) 2 = Some bs /\ _ = _ =>
        apply (ia_order_read M a hv _ RC); [lia | unfold IA_ORD; lia | reflexivity]
    end.

  (* the shadow byte of order[hv]'s granule, at both bytes' common shadow address *)
  Lemma ia_order_shadow : exists k, 0 <= k < 8 /\ (k = 0 \/ (IA_ORD + 2 * hv) mod 2 ^ 3 + 1 < k)
    /\ exists bs, rdn s6a_segs M (zw ((IA_ORD + 2 * hv) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
  Proof.
    pose proof (iaorder_gran hv Hhv) as (G1 & G2).
    destruct (sh_byte s6a_segs M IA_ORD 38 (IA_ORD + 2 * hv + 1) Zo ltac:(unfold IA_ORD; lia) ltac:(lia)
                ltac:(unfold IA_ORD; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    exists k. split; [exact Hk|]. split.
    - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
    - rewrite <- G1. exact Rk.
  Qed.

  Local Ltac post R' Hms HR Hfr :=
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BODY" T end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G26-BODY" G end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].

  Lemma ill_body_loop : hv + 1 < nc ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_B) M s6a_rom)
                  (mkst R' (zw ill_H)
                        (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (zw (S + 168 + arr_get order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ 3) /\ getr R' 19 = zw (bits - 3)
      /\ getr R' 16 = zw (hv + 2) /\ getr R' 11 = zw (IA_ORD + 2 * (hv + 1)) /\ getr R' 14 = zw (IA_ORD + 2 * (hv + 1))
      /\ getr R' 15 = zw (nc - (hv + 1))
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 17; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. destruct ia_order_shadow as (k & Hk & Hok & Rk'). pre. unfold ill_B, ill_H.
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs illHX_C 50%nat [false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (7, EVar 41%nat); (6, EVar 34%nat); (16, EVar 35%nat);
         (11, EVar 36%nat); (14, EVar 36%nat); (15, EVar 37%nat); (20, EVar 38%nat); (19, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 20); (36%nat, 2^48); (37%nat, 20); (38%nat, 2^64);
         (39%nat, 64); (40%nat, 19); (41%nat, 2^48)]
        NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; hv + 1; (addr! AddrA.d_inflate__order) + 2 * hv; nc - hv; hold; bits;
                   arr_get order_a hv; S + 168] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xd30))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      all: try exact Rk'.
      all: try order_rd.
      all: try sh_rd.
      all: try sh_sep.
      all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BL0" G end.
      post R' Hms HR Hfr.
      split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      fr_done Hfr.
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      unfold IA_ORD in Hslow, Rk'.
      assert (Hland : Z.land ((addr! AddrA.d_inflate__order) + 2 * hv) 7 + 1 < k) by (rewrite land7_mod by lia; exact Hslow).
      symF_open s6a_segs illHX_C 50%nat [false; true; true; false; true]
        [RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 40%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (7, EVar 41%nat); (6, EVar 34%nat); (16, EVar 35%nat);
         (11, EVar 36%nat); (14, EVar 36%nat); (15, EVar 37%nat); (20, EVar 38%nat); (19, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 20); (36%nat, 2^48); (37%nat, 20); (38%nat, 2^64);
         (39%nat, 64); (40%nat, 19); (41%nat, 2^48); (42%nat, 8)]
        NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; hv + 1; (addr! AddrA.d_inflate__order) + 2 * hv; nc - hv; hold; bits;
                   arr_get order_a hv; S + 168; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xd30))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      all: try exact Rk'.
      all: try order_rd.
      all: try sh_rd.
      all: try sh_sep.
      all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BL1" G end.
      post R' Hms HR Hfr.
      split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
      fr_done Hfr.
  Qed.

  Lemma ill_body_exit : hv + 1 = nc ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_B) M s6a_rom)
                  (mkst R' (zw ill_X)
                        (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (zw (S + 168 + arr_get order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ 3) /\ getr R' 19 = zw (bits - 3)
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 17; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Heq. destruct ia_order_shadow as (k & Hk & Hok & Rk'). pre. unfold ill_B, ill_X.
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs illHX_C 50%nat [false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0)]   (* 1.4: no frame-408 read; t2 *)
        [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (7, EVar 41%nat); (6, EVar 34%nat); (16, EVar 35%nat);
         (11, EVar 36%nat); (14, EVar 36%nat); (15, EVar 37%nat); (20, EVar 38%nat); (19, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 20); (36%nat, 2^48); (37%nat, 20); (38%nat, 2^64);
         (39%nat, 64); (40%nat, 19); (41%nat, 2^48)]
        NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; hv + 1; (addr! AddrA.d_inflate__order) + 2 * hv; nc - hv; hold; bits;
                   arr_get order_a hv; S + 168] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xd30))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      all: try exact Rk'.
      all: try order_rd.
      all: try sh_rd.
      all: try sh_sep.
      all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BX0" G end.
      post R' Hms HR Hfr. fr_done Hfr.
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      unfold IA_ORD in Hslow, Rk'.
      assert (Hland : Z.land ((addr! AddrA.d_inflate__order) + 2 * hv) 7 + 1 < k) by (rewrite land7_mod by lia; exact Hslow).
      symF_open s6a_segs illHX_C 50%nat [false; true; true; false; false]
        [RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 40%nat); RVal (ELit 0)]   (* 1.4: no frame-408 read *)
        [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (7, EVar 41%nat); (6, EVar 34%nat); (16, EVar 35%nat);
         (11, EVar 36%nat); (14, EVar 36%nat); (15, EVar 37%nat); (20, EVar 38%nat); (19, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 20); (36%nat, 2^48); (37%nat, 20); (38%nat, 2^64);
         (39%nat, 64); (40%nat, 19); (41%nat, 2^48); (42%nat, 8)]
        NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; hv + 1; (addr! AddrA.d_inflate__order) + 2 * hv; nc - hv; hold; bits;
                   arr_get order_a hv; S + 168; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xd30))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
      all: try exact Rk'.
      all: try order_rd.
      all: try sh_rd.
      all: try sh_sep.
      all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                  replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BX1" G end.
      post R' Hms HR Hfr. fr_done Hfr.
  Qed.
End Body.
End FXG.
