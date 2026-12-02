(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Ll1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, arm LENLENS (       ,           ): the order loop's entry and head on the set-16 dsl ASan image,
   footprint form (                             r0; offsets from AddrA.f_inflate). At the arm (+0xcb0): next (s5) to
   frame 496; ncode through frame 104 and have through frame 216, each shadow byte checked (s5 := have's shadow
   address); have >= ncode goes to the zero fill (+0x13c8); else the loop head +0xd0c with a6 = have + 1,
   a1 = a4 = &order[have] (inflate.c's order, AddrA.d_inflate__order), a5 = ncode - have, a3 = ncode, t1 = &have.
   At the head: bits >= 3 to the body (+0xd4c); bits <= 2 and have (s8) <> 0: one PULLBYTE from frame 496's next (its
   shadow byte checked; bits |= 8); have = 0 leaves (`j +0x4bf0`). The J6BA twins are IbA_Tab3a / Tab4a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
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

(** inflate.c's order[19] in the ASan image (the same values as infback.c's) *)
Definition IA_ORD : Z := AddrA.d_inflate__order.

Lemma ia_order_range : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [intro HH; discriminate HH | reflexivity]|]).
  subst i. vm_compute; split; [intro HH; discriminate HH | reflexivity].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma iaorder_chk : chk_rom s6a_segs IA_ORD (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iaorder_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* the code points: the arm, the loop head, the body, the zero fill, the leave site *)
Definition ill_A : Z := (addr! (AddrA.f_inflate + 0xc9c)).
Definition ill_H : Z := (addr! (AddrA.f_inflate + 0xcf8)).
Definition ill_B : Z := (addr! (AddrA.f_inflate + 0xd30)).
(* zlib 1.4 (                 ): the zero fill is +0x1468 (the entry's bgeu target) and the leave stub +0x48c0 (ld s7,
   288(s1); the shadow check of &next_out), read off the 1.4 code; S4's pass had left 1.3.1's +0x13c8 and a stale
   +0x4b48. In the 1.4 LENLENS next stays in s10 through the whole arm: no frame-496 store at the entry, no reload in
   the loop. The shadow pointer of S + 156 is s7 (was s5), and t2 holds the lens base S + 168 from the entry on. *)
Definition ill_Z : Z := (addr! (AddrA.f_inflate + 0x1468)).
Definition ill_V : Z := (addr! (AddrA.f_inflate + 0x48c0)).
Definition illHZ_C : cfg := CFG [] [] [] [ill_H; ill_Z] [].
Definition illB_C : cfg := CFG [] [] [] [ill_B] [].
Definition illV_C : cfg := CFG [] [] [] [ill_V] [].

(** the arm's entry: to the loop head (have < ncode) or to the zero fill *)
Section Go.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S x hv nc : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hhv : 0 <= hv < 2 ^ 32.
  Hypothesis Hnc : 0 <= nc < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C104 : cell s6a_segs M (FA + 128) 8 (S + 144).
  Hypothesis C216 : cell s6a_segs M (FA + 208) 8 (S + 156).
  Hypothesis Cnc : cell s6a_segs M (S + 144) 4 nc.
  Hypothesis Chv : cell s6a_segs M (S + 156) 4 hv.
  (* 1.4: in W496's place (the 1.3.1 entry stored next to frame 496), frame 400's CONST cell: the entry loads the lens
     base S + 168 into t2 *)
  Hypothesis C400 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 144) ltac:(lia)) as R128;
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    rewrite shadow_of_div in R128, R140; unfold SHB in R128, R140.

  (* 1.4: no frame-496 store; the shadow pointer is s7 (x23), and t2 (x7) = S + 168 *)
  Lemma ill_go_loop : hv < nc ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_A) M s6a_rom) (mkst R' (zw ill_H) M s6a_rom)
      /\ getr R' 16 = zw (hv + 1) /\ getr R' 14 = zw (IA_ORD + 2 * hv) /\ getr R' 11 = zw (IA_ORD + 2 * hv)
      /\ getr R' 15 = zw (nc - hv) /\ getr R' 13 = zw nc /\ getr R' 6 = zw (S + 156)
      /\ getr R' 23 = zw ((S + 156) / 2 ^ 3 + 2147450880) /\ getr R' 7 = zw (S + 168)
      /\ (forall q, reg_in q [6; 7; 11; 13; 14; 15; 16; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. pre. unfold ill_A, ill_H, IA_ORD.
    symF_open s6a_segs illHZ_C 40%nat [true; true; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 38%nat);
       RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^32); (37%nat, 2^32); (38%nat, 2^48)]
      NoRegions [FA; x; S + 144; S + 156; nc; hv; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xc9c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-GOL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-GOL" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G16-GOL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G14-GOL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G11-GOL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G15-GOL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G23-GOL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    fr_done Hfr.
  Qed.

  (* 1.4: as ill_go_loop: no frame-496 store, shadow pointer s7, t2 = S + 168 *)
  Lemma ill_go_exit : nc <= hv ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_A) M s6a_rom) (mkst R' (zw ill_Z) M s6a_rom)
      /\ getr R' 16 = zw hv /\ getr R' 13 = zw nc /\ getr R' 6 = zw (S + 156)
      /\ getr R' 23 = zw ((S + 156) / 2 ^ 3 + 2147450880) /\ getr R' 7 = zw (S + 168)
      /\ (forall q, reg_in q [6; 7; 11; 13; 16; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hge. pre. unfold ill_A, ill_Z.
    symF_open s6a_segs illHZ_C 40%nat [true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 38%nat);
       RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^32); (37%nat, 2^32); (38%nat, 2^48)]
      NoRegions [FA; x; S + 144; S + 156; nc; hv; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xc9c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-GOX" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-GOX" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G23-GOX" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    fr_done Hfr.
  Qed.
End Go.

(** bits >= 3 at the head: straight to the body *)
Lemma ill_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 19 = zw bits -> 3 <= bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R' (zw ill_B) M s6a_rom)
    /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H19 Hb. unfold ill_H, ill_B.
  symF_open s6a_segs illB_C 10%nat [true] (@nil (option expr)) [(19, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xcf8))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

(** bits <= 2 and have = 0 at the head: the leave site *)
Lemma ill_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 19 = zw bits -> getr R 27 = zw 0 -> 0 <= bits <= 2 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R' (zw ill_V) M s6a_rom)
    /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H19 H24 Hb. unfold ill_H, ill_V.
  symF_open s6a_segs illV_C 10%nat [false; false] (@nil (option expr)) [(19, EVar 32%nat); (27, ELit 0)] [(32%nat, 3)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xcf8))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Lemma or8_small : forall bits, 0 <= bits <= 2 -> Z.lor bits 8 = bits + 8.
Proof.
  intros bits Hb. destruct (Z.eq_dec bits 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec bits 1) as [->|]; [reflexivity|].
  replace bits with 2 by lia. reflexivity.
Qed.

(** bits <= 2 and have <> 0 at the head: one PULLBYTE from frame 496's next (1.4: from s10's next, which it advances) *)
Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA x hold bits have b P L : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 2.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  (* 1.4: next is in s10 (x26), not in frame 496: 1.3.1's DPF / C496 / W496 (the frame cell, its separation and its
     write permission) give way to the register fact, and the pull stores nothing *)
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_le_mono_r 2 bits 2 ltac:(lia) ltac:(lia)) as P2.

  Lemma ill_byte :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R' (zw ill_B) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 26 = zw (x + 1)
      /\ (forall q, reg_in q [12; 17; 19; 20; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    pre. pose proof (or8_small bits Hb) as OR8. unfold ill_H, ill_B.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs illB_C 30%nat [false; true; false] [RVal (ELit 0); RVal (EVar 37%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (19, EVar 34%nat); (27, EVar 35%nat);
         (26, EVar 36%nat)]
        [(32%nat, 2^59); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [FA; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xcf8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BYTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BYTE0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G26-BYTE0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A;
              first [rewrite OR8; reflexivity | f_equal; lia | match goal with |- ?G => idtac "G19-BYTE0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]
             | fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs illB_C 30%nat [false; true; true; true] [RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (19, EVar 34%nat); (27, EVar 35%nat);
         (26, EVar 36%nat)]
        [(32%nat, 2^59); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [FA; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xcf8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BYTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BYTE1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G26-BYTE1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A;
              first [rewrite OR8; reflexivity | f_equal; lia | match goal with |- ?G => idtac "G19-BYTE1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]
             | fr_done Hfr].
  Qed.
End Pull.
End FXG.
