(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl8a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS's BAD tail and leave tails (TABLE's and LENLENS's moved
   to       's InflA_Ll5a). BAD: "invalid bit length repeat" (.str.10) from the fill (+0x3b08) and from 16 with have =
   0 (+0x3c08): the message through frame 224, mode's shadow byte (frame 448), mode := frame 472 (BAD) through ra :=
   frame 408 (+0x3c3c), a0 / t5 / t4 / t3 / t6 / t2 reloaded, the dispatch +0x46c; next is already in frame 496 at
   1.4. The leave tails, each ending at inf_leave +0x4b5c after &next_out's shadow byte (frame 360), with s7 := ret
   (frame 288): DISTS's Z_TREES (+0x48c0); the decode PULL (+0x48e8: bits := s3 + 8 t2, next := t3 + t2, t2 / t3 keep
   have0 / next0; t5 / t4 / t3 reloaded); 16's PULL (+0x4a34: s10 := t4, s3 := t1; t4 / t3 reloaded); 17 / 18's
   (+0x49a8: s3 := t1; t4 / t3 / s10 reloaded, s10 from frame 496).
   The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl6a.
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.

Section Tails.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP rt : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R24, R48; unfold SHB in R8, R24, R48.

  (** DISTS's Z_TREES leave *)
  Lemma ia_leave_trees :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_VT) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw rt /\ (forall q, reg_in q [11; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa HZ HZa Hrt DS DZS DZF AmS AmF AmZ Zs Zz C296 C368 C440 FpF FpS FpSs FpZ FpZs.
    pre. unfold icl_VT, pca_leave.
    symF_open s6a_segs (CFG [] [] [] [pca_leave] []) 20%nat [true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; 0; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48c0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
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
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVZ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVZ" T end; fail]|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** CODELENS's decode PULL leave: t2 = have0, t3 = next0, s3 = bits0 (the decode's entry values) *)
  Lemma ia_leave_dec : forall b0 hv0 x0 lf, getr R 7 = zw hv0 -> getr R 28 = zw x0 -> getr R 19 = zw b0 ->
    0 <= b0 < 64 -> 0 <= hv0 < 2 ^ 31 -> 0 <= x0 <= 2 ^ 47 -> 0 <= lf < 2 ^ 64 -> b0 + 8 * hv0 < 64 ->
    cell s6a_segs M (FA + 112) 8 lf -> cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_V) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (b0 + 8 * hv0) /\ getr R' 26 = zw (x0 + hv0) /\ getr R' 29 = zw lf /\ getr R' 23 = zw rt
      /\ getr R' 28 = zw (S + 28) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [7; 11; 19; 23; 26; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa HZ HZa Hrt DS DZS DZF AmS AmF AmZ Zs Zz C296 C368 C440 FpF FpS FpSs FpZ FpZs.
    intros b0 hv0 x0 lf H7 H28 H19 Hb Hhv Hx Hlf Hbb C112 C448. pre. unfold icl_V, pca_leave.
    symF_open s6a_segs (CFG [] [] [] [pca_leave] []) 30%nat [true]
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (28, EVar 34%nat); (19, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 64); (36%nat, 2^64); (37%nat, 2^60);
       (38%nat, 2^64); (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; hv0; x0; b0; rt; (S + 8) / 2 ^ 3 + 2147450880; lf; S + 28; (ZP + 24) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48e8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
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
    1: symF_cut_sc.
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
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVD" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia;
                                                        rewrite ?Z.mod_small by lia; lia
                                           | match goal with |- ?G => idtac "G19-LVD" G end; fail])|].
    split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia;
                                                        rewrite ?zalu_srl_small by nia; rewrite ?Z.mod_small by lia;
                                                        rewrite ?Z.div_mul by lia; lia
                                           | match goal with |- ?G => idtac "G26-LVD" G end; fail])|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|]. split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** 16's PULL leave: t4 = next, t1 = bits *)
  Lemma ia_leave_p16 : forall x bt lf, getr R 29 = zw x -> getr R 6 = zw bt ->
    0 <= x < 2 ^ 64 -> 0 <= bt < 2 ^ 64 -> 0 <= lf < 2 ^ 64 -> cell s6a_segs M (FA + 112) 8 lf ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_V16) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 19 = zw bt /\ getr R' 23 = zw rt /\ getr R' 29 = zw lf
      /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [11; 19; 23; 26; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa HZ HZa Hrt DS DZS DZF AmS AmF AmZ Zs Zz C296 C368 C440 FpF FpS FpSs FpZ FpZs.
    intros x bt lf H29 H6 Hx Hbt Hlf C112. pre. unfold icl_V16, pca_leave.
    symF_open s6a_segs (CFG [] [] [] [pca_leave] []) 30%nat [true]
      [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (6, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^48);
       (38%nat, 2^60)]
      NoRegions [FA; x; bt; rt; lf; S + 28; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4a34))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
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
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV16" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV16" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** 17 / 18's PULL leave: t1 = bits, next from frame 496 *)
  Lemma ia_leave_p17 : forall bt x lf, getr R 6 = zw bt -> 0 <= bt < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> 0 <= lf < 2 ^ 64 ->
    cell s6a_segs M (FA + 112) 8 lf -> cell s6a_segs M (FA + 496) 8 x ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_V17) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw bt /\ getr R' 23 = zw rt /\ getr R' 29 = zw lf /\ getr R' 28 = zw (S + 28)
      /\ getr R' 26 = zw x
      /\ (forall q, reg_in q [11; 19; 23; 26; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa HZ HZa Hrt DS DZS DZF AmS AmF AmZ Zs Zz C296 C368 C440 FpF FpS FpSs FpZ FpZs.
    intros bt x lf H6 Hbt Hx Hlf C112 C496. pre. unfold icl_V17, pca_leave.
    symF_open s6a_segs (CFG [] [] [] [pca_leave] []) 30%nat [true]
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (6, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^64);
       (38%nat, 2^60)]
      NoRegions [FA; bt; rt; lf; S + 28; x; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x49a8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV17" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV17" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** "invalid bit length repeat": the fill's (+0x3b08) and 16's (+0x3c08) BAD tails *)
  Local Ltac bad_tail R' HR Hfr Hms :=
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BT" T end; fail]|];
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]; split; [rg HR (31%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|]; split; [rg HR (7%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|]; split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  Lemma ia_bad_rep : forall (fill : bool) f432 lf, 0 <= f432 < 2 ^ 64 -> 0 <= lf < 2 ^ 64 ->
    cell s6a_segs M (FA + 224) 8 (ZP + 48) -> cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 408) 8 (S + 8) -> cell s6a_segs M (FA + 472) 8 16209 -> cell s6a_segs M (FA + 416) 8 f432 ->
    cell s6a_segs M (FA + 112) 8 lf ->
    cell s6a_segs M (FA + 464) 8 (S + 108) -> cell s6a_segs M (FA + 480) 8 (S + 56) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (if fill then icl_BF else icl_X16)) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__10))
                               (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 1 = zw (S + 8) /\ getr R' 31 = zw (S + 108) /\ getr R' 28 = zw (S + 28) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 10 = zw f432 /\ getr R' 29 = zw lf
      /\ (forall q, reg_in q [1; 7; 10; 11; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa HZ HZa Hrt DS DZS DZF AmS AmF AmZ Zs Zz C296 C368 C440 FpF FpS FpSs FpZ FpZs.
    intros fill f432 lf Hf Hlf C224 C448 C408 C472 C416 C112 C464 C480 WZ WS8. pre. unfold itab_D.
    destruct fill; unfold icl_BF, icl_X16.
    - symF_open s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [true; true]
        [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 16209);
         RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^64);
         (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48)]
        NoRegions [FA; 0; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8; f432; lf; S + 28; S + 108; S + 56]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3b08))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BTF" G end.
      bad_tail R' HR Hfr Hms.
    - symF_open s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [true; false]
        [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 16209);
         RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^64);
         (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48)]
        NoRegions [FA; 0; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8; f432; lf; S + 28; S + 108; S + 56]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3c08))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BT16" G end.
      bad_tail R' HR Hfr Hms.
  Qed.
End Tails.
End FXG.
