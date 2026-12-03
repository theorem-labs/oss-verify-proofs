(*               speed edit (                  , released to           by          ; lead's order), PROOF ONLY, statements
   unchanged, of          's port md5                                  (           donor                                 ):
   (1) Local Ltac hide_disj17 / unhide_disj17: the disjunctive hypotheses (DS) are wrapped in id before each symexF walk, so
       the walk's side lia calls do not case-split on them, and unwrapped before cl_side / sh_rd / sh_sep / side;
   (2) the 7 walks cut by          's SymSplitF6a method (its                                                  , the counts
       read from a       build): one sentence per tagged goal;
   (3) the access goals: Local Ltac clear_divs17, base17, acc_pick2, and the closer first [acc_pick | idx; acc_pick2 | try
       symexF_acc]: the code-table reads need the Section's idx (BITSv form) before their bound applies, and the base of the
       address is found down the whole left spine of the sum;
   (4) the zify flag line made #[local] (RULING    , class A, as the imported Cl1a / Ll1a-4a do since          's       
       editions); the text sets the flag itself. *)
(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): the decode at the loop's head +0x1710 and its PULL. At the head
   t0 = the mask, a6 = lencode, s4 = hold, s3 = bits, t2 = have, t3 = next (= frame 496). The decode stores t3 to
   frame 496 on both of its exits and sets s11 := t2, t1 := bits; decoded (+0x17e8) has t4 = the index, a3 =
   here.bits; the PULL's head (+0x174c) has a1 = next, t5 := bits. A trip reads next back from frame 496 (s7),
   stores next + 1 there, reloads t6 := frame 464 (S + 108); decoded after it reloads t5 := frame 448.
   The 1.3.1 text: ASan inflate() G4, arm CODELENS (       ,           ): the decode at the loop's head (+0x1658) and
   its PULL on the set-16 dsl ASan image, footprint form (see InflA_Cl1a's header). t0 holds BITS(lenbits)'s mask
   2^lenbits - 1 and a6 the code table (lencode) for the whole loop. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a.
Import ListNotations.
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base *)
Local Ltac clear_divs17 := repeat match goal with H : context [Z.div _ _] |- _ => clear H | H : context [Z.modulo _ _] |- _ => clear H end.
(*               speed helper (proof search only): acc_pick with the BASE of the access address found down the whole
   left spine of + (acc_pick takes only the outermost left operand, so S + 1384 + i * 2 ^ 2 + 1 missed rng RNG S ..) *)
Local Ltac base17 A := lazymatch A with ?X + _ => base17 X | _ => constr:(A) end.
Local Ltac acc_pick2 :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := base17 A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | first [(clear_divs17; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia)]]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := base17 A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := lazymatch A with ?X + _ => X | _ => A end in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := lazymatch A with ?X + _ => X | _ => A end in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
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
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac unhide_disj17 := repeat match goal with H : @id Prop ?P |- _ => change P in H end.

Definition iclD_C : cfg := CFG [] [] [] [icl_D] [].
Definition iclP_C : cfg := CFG [] [] [] [icl_P] [].

(*            1.4: the loop keeps next in frame 496 *)
Definition icl_m496 (M : word -> option byte) (FA v : Z) : word -> option byte :=
  wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 v).

Section Dec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits lb hve x : Z) (codes : Z -> Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H5 : getr R 5 = zw (2 ^ lb - 1).
  Hypothesis H16 : getr R 16 = zw (S + 1384).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H7 : getr R 7 = zw hve.    (*            1.4: t2 = have *)
  Hypothesis H28 : getr R 28 = zw x.    (*            1.4: t3 = next *)
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 10.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hhve : 0 <= hve < 2 ^ 64.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis TAB : cells s6a_segs M (S + 1384) 4 4 1444 codes.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (BITSv_bound hold lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= BITSv hold lb < 1024) by (change 1024 with (2 ^ 10); lia);
    pose proof (ia_shadow_of_range (S + 1384 + BITSv hold lb * 2 ^ 2 + 1) ltac:(lia)) as RE;
    rewrite shadow_of_div in RE; unfold SHB in RE;
    pose proof (code_bits_range (codes (BITSv hold lb))) as Rb;
    assert (P2 : 2 <= 2 ^ lb <= 1024) by (split; [change 2 with (2 ^ 1); apply Z.pow_le_mono_r; lia | lia]).

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
        apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?imask_land by lia.

  (** here.bits <= bits: decoded; frame 496 := next, s11 := t2, t1 := bits *)
  Lemma icl_dec_hit : code_bits (codes (BITSv hold lb)) <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw icl_D) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 29 = zw (BITSv hold lb) /\ getr R' 13 = zw (code_bits (codes (BITSv hold lb)))
      /\ getr R' 6 = zw bits /\ getr R' 27 = zw hve
      /\ (forall q, reg_in q [6; 11; 13; 27; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H5 H16 H26 H19 H7 H28 HFA HS HSa Hlb Hh Hb Hhve Hx AmS AmF DS Zs TAB W496 FpF FpS FpSs.
    intros Hcb. pre. unfold icl_H, icl_D, icl_m496.
    hide_disj17.
    symF_open s6a_segs iclD_C 30%nat [false; true] [RVal (ELit 0); RVal (EVar 38%nat)]
      [(21, ELit 2147450880); (5, EVar 32%nat); (16, EVar 33%nat); (20, EVar 34%nat); (19, EVar 35%nat);
       (7, EVar 36%nat); (28, EVar 37%nat); (9, EVar 39%nat)]
      [(32%nat, 1025); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 256);
       (39%nat, 2^59)]
      NoRegions [2 ^ lb - 1; S + 1384; hold; bits; hve; x; code_bits (codes (BITSv hold lb)); FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1710))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DH" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DH" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A; idx;
            first [reflexivity | match goal with |- ?G => idtac "G29-DH" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  (** here.bits > bits: to the PULL's head; frame 496 := next, a1 := next, t1 := t5 := bits, s11 := t2 *)
  Lemma icl_dec_short : bits < code_bits (codes (BITSv hold lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw icl_P) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 11 = zw x /\ getr R' 6 = zw bits /\ getr R' 30 = zw bits /\ getr R' 27 = zw hve
      /\ (forall q, reg_in q [6; 11; 13; 27; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H5 H16 H26 H19 H7 H28 HFA HS HSa Hlb Hh Hb Hhve Hx AmS AmF DS Zs TAB W496 FpF FpS FpSs.
    intros Hcb. pre. unfold icl_H, icl_P, icl_m496.
    hide_disj17.
    symF_open s6a_segs iclP_C 30%nat [false; false] [RVal (ELit 0); RVal (EVar 38%nat)]
      [(21, ELit 2147450880); (5, EVar 32%nat); (16, EVar 33%nat); (20, EVar 34%nat); (19, EVar 35%nat);
       (7, EVar 36%nat); (28, EVar 37%nat); (9, EVar 39%nat)]
      [(32%nat, 1025); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 256);
       (39%nat, 2^59)]
      NoRegions [2 ^ lb - 1; S + 1384; hold; bits; hve; x; code_bits (codes (BITSv hold lb)); FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1710))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
    all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DS" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DS" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Dec.

(** the PULL's head with have = 0: the leave site *)
Lemma icl_pull_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw icl_V) M s6a_rom)
    /\ (forall q, reg_in q []%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold icl_P, icl_V.
  symF_open s6a_segs iclV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x174c))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

(** a trip of the PULL: the byte b at next x (an input range [P, P + L) with shz shadow);            1.4: a1 = next
    and frame 496 = next, t5 = t1 = the bit count bt, s11 = have *)
Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bt lb have x b P L : Z) (codes : Z -> Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H5 : getr R 5 = zw (2 ^ lb - 1).
  Hypothesis H16 : getr R 16 = zw (S + 1384).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H6 : getr R 6 = zw bt.
  Hypothesis H30 : getr R 30 = zw bt.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 10.
  Hypothesis Hh : 0 <= hold < 2 ^ bt.
  Hypothesis Hbt : 0 <= bt < 10.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C464 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis TAB : cells s6a_segs M (S + 1384) 4 4 1444 codes.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (Z.pow_le_mono_r 2 bt 9 ltac:(lia) ltac:(lia)) as P2b;
    assert (Hh' : 0 <= (b * 2 ^ bt + hold) < 2 ^ 17) by (nia);
    pose proof (BITSv_bound (b * 2 ^ bt + hold) lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= BITSv (b * 2 ^ bt + hold) lb < 1024) by (change 1024 with (2 ^ 10); lia);
    pose proof (ia_shadow_of_range (S + 1384 + BITSv (b * 2 ^ bt + hold) lb * 2 ^ 2 + 1) ltac:(lia)) as RE;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    rewrite shadow_of_div in RE, Rx, R8; unfold SHB in RE, Rx, R8;
    pose proof (code_bits_range (codes (BITSv (b * 2 ^ bt + hold) lb))) as Rb;
    assert (P2 : 2 <= 2 ^ lb <= 1024) by (split; [change 2 with (2 ^ 1); apply Z.pow_le_mono_r; lia | lia]);
    assert (SL : zalu ALU_SLL b bt = b * 2 ^ bt) by (rewrite zalu_sll_small by nia; reflexivity).

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
        apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?zalu_sll_small by nia; rewrite ?imask_land by (lia).

  Local Ltac finish R' HR Hfr Hms :=
    exists R'; split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PULL" T end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; idx; lia|];
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A; idx;
            first [reflexivity | f_equal; f_equal; lia
                  | match goal with |- ?G => idtac "G29-PULL" G end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A;
            first [reflexivity | match goal with |- ?G => idtac "G13-PULL" G end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|];
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; lia|];
    split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|];
    split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A; reflexivity|].

  (** still short after the byte: back to the PULL's head; frame 496 := next + 1 *)
  Lemma icl_pull_more : bt + 8 < code_bits (codes (BITSv (b * 2 ^ bt + hold) lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw icl_P) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 29 = zw (BITSv (b * 2 ^ bt + hold) lb)
      /\ getr R' 13 = zw (code_bits (codes (BITSv (b * 2 ^ bt + hold) lb)))
      /\ getr R' 6 = zw (bt + 8) /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 30 = zw (bt + 8)
      /\ (forall q, reg_in q [6; 11; 13; 20; 23; 27; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H5 H16 H26 H11 H6 H30 H24 HFA HS HSa Hlb Hh Hbt Hhv Hbb HP HL HPL Hx AmS AmP AmF DS Zs Zp Cb
              C496 C448 C464 TAB W496 FpF FpS FpSs FpP FpPs.
    intros Hcb. pre. unfold icl_P, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - hide_disj17.
      symF_open s6a_segs iclP_C 40%nat [true; false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (16, EVar 34%nat); (20, EVar 35%nat);
         (11, EVar 36%nat); (6, EVar 37%nat); (30, EVar 37%nat); (27, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 1025); (34%nat, 2^48); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (40%nat, 256); (41%nat, 256); (42%nat, 2^48)]
        NoRegions [FA; 2 ^ lb - 1; S + 1384; hold; x; bt; have; 0; b; code_bits (codes (BITSv (b * 2 ^ bt + hold) lb));
                   S + 108; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x174c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM0" G end.
      finish R' HR Hfr Hms.
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; f_equal; lia | fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      hide_disj17.
      symF_open s6a_segs iclP_C 40%nat [true; true; true; false; true]
        [RVal (EVar 39%nat); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (16, EVar 34%nat); (20, EVar 35%nat);
         (11, EVar 36%nat); (6, EVar 37%nat); (30, EVar 37%nat); (27, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 1025); (34%nat, 2^48); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (39%nat, 8); (40%nat, 256); (41%nat, 256); (42%nat, 2^48)]
        NoRegions [FA; 2 ^ lb - 1; S + 1384; hold; x; bt; have; k; b; code_bits (codes (BITSv (b * 2 ^ bt + hold) lb));
                   S + 108; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x174c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM1" G end.
      finish R' HR Hfr Hms.
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; f_equal; lia | fr_done Hfr].
  Qed.

  (** decoded after the byte: t5 := frame 448 (shadow_of (S + 8)), decoded; frame 496 := next + 1 *)
  Lemma icl_pull_done : code_bits (codes (BITSv (b * 2 ^ bt + hold) lb)) <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw icl_D) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 29 = zw (BITSv (b * 2 ^ bt + hold) lb)
      /\ getr R' 13 = zw (code_bits (codes (BITSv (b * 2 ^ bt + hold) lb)))
      /\ getr R' 6 = zw (bt + 8) /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [6; 11; 13; 20; 23; 27; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H5 H16 H26 H11 H6 H30 H24 HFA HS HSa Hlb Hh Hbt Hhv Hbb HP HL HPL Hx AmS AmP AmF DS Zs Zp Cb
              C496 C448 C464 TAB W496 FpF FpS FpSs FpP FpPs.
    intros Hcb. pre. unfold icl_P, icl_D, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - hide_disj17.
      symF_open s6a_segs iclD_C 40%nat [true; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (16, EVar 34%nat); (20, EVar 35%nat);
         (11, EVar 36%nat); (6, EVar 37%nat); (30, EVar 37%nat); (27, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 1025); (34%nat, 2^48); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (40%nat, 256); (41%nat, 256); (42%nat, 2^48); (43%nat, 2^60)]
        NoRegions [FA; 2 ^ lb - 1; S + 1384; hold; x; bt; have; 0; b; code_bits (codes (BITSv (b * 2 ^ bt + hold) lb));
                   S + 108; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x174c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PD0" G end.
      finish R' HR Hfr Hms.
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      hide_disj17.
      symF_open s6a_segs iclD_C 40%nat [true; true; true; false; false]
        [RVal (EVar 39%nat); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (16, EVar 34%nat); (20, EVar 35%nat);
         (11, EVar 36%nat); (6, EVar 37%nat); (30, EVar 37%nat); (27, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 1025); (34%nat, 2^48); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (39%nat, 8); (40%nat, 256); (41%nat, 256); (42%nat, 2^48); (43%nat, 2^60)]
        NoRegions [FA; 2 ^ lb - 1; S + 1384; hold; x; bt; have; k; b; code_bits (codes (BITSv (b * 2 ^ bt + hold) lb));
                   S + 108; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x174c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | idx; acc_pick2 | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (unhide_disj17); (try cl_side); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: unhide_disj17. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PD1" G end.
      finish R' HR Hfr Hms.
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
  Qed.
End Pull.
End FXG.
