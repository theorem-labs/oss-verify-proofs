(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl7a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): the LENS and DISTS returns. LENS built (+0x1bd0 -> +0x21e0):
   next's shadow byte again (s6), distcode := next (frames 192 / 96), distbits := 6 (frame 120), nlen / ndist through
   frames 144 / 136 (their shadow bytes through frame 504 and s10, both set at the arm's entry), inflate_table(DISTS,
   lens + nlen, ndist, &next, &distbits, work) by jal at +0x2274 (ra = +0x2278). LENS not built: ret (frame 288), a0 /
   ra / t5 / t4 / t3 / t6 / t2 reloaded, .str.12, mode := BAD (+0x3aac), the dispatch. DISTS not built: ret, .str.13,
   t5, mode := BAD, a0, then +0x3c50 reloads t4 / t3 / t6 / t2, the dispatch. DISTS built (+0x2df4): ret := 0, mode :=
   LEN_, a0 / t4 / t3 / t6 reloaded and s10 := frame 496 (next); t2 is NOT reloaded; Z_TREES leaves (+0x48c0), else
   LEN_'s entry +0x2e3c. The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl6a.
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

Section Ret.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP lf f432 : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlf : 0 <= lf < 2 ^ 64.
  Hypothesis Hf : 0 <= f432 < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 f432.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C240 : cell s6a_segs M (FA + 112) 8 lf.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Hypothesis W296 : forall y : word, FA + 288 <= bv_unsigned y < FA + 296 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 160) ltac:(lia)) as R144;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    pose proof (ia_shadow_of_range (S + 148) ltac:(lia)) as R132;
    pose proof (ia_shadow_of_range (S + 152) ltac:(lia)) as R136;
    rewrite shadow_of_div in R8, R144, R112, R124, R132, R136;
    unfold SHB in R8, R144, R112, R124, R132, R136.

  (** LENS built: the DISTS call;            1.4: s6 (x22) = next's shadow address, s10 (x26) = ndist's and frame
      504 = nlen's (the arm's entry) *)
  Lemma icl_lens_ok : forall nl nd nxv,
    getr R 10 = zw 0 -> getr R 22 = zw ((S + 160) / 2 ^ 3 + 2147450880) ->
    getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) ->
    257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= nxv < 2 ^ 64 ->
    cell s6a_segs M (FA + 192) 8 (S + 128) -> cell s6a_segs M (FA + 144) 8 (S + 148) ->
    cell s6a_segs M (FA + 136) 8 (S + 152) -> cell s6a_segs M (FA + 96) 8 (S + 160) ->
    cell s6a_segs M (FA + 400) 8 (S + 168) -> cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 160) 8 nxv ->
    cell s6a_segs M (FA + 120) 8 (S + 140) -> cell s6a_segs M (S + 148) 4 nl -> cell s6a_segs M (S + 152) 4 nd ->
    cell s6a_segs M (FA + 88) 8 (S + 808) ->
    (forall y : word, S + 128 <= bv_unsigned y < S + 144 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_LR) M s6a_rom)
                 (mkst R' (zw AddrA.f_inflate_table)
                       (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nxv)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6a_rom)
      /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + nl * 2 ^ 1) /\ getr R' 12 = zw nd /\ getr R' 13 = zw (S + 160)
      /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw icl_DR
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa Hlf Hf DS AmS AmF Zs FpF FpS FpSs.
    intros nl nd nxv H10 H22 H26 Hnl Hnd Hnx C160 C120 C112 C88 C408 C504 Cnx C184 Cnl Cnd C80 WS. pre.
    unfold icl_LR, icl_DR.
    symF_open s6a_segs (CFG [] [] [] [AddrA.f_inflate_table] []) 60%nat [true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 0); (22, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^60); (41%nat, 2^64); (42%nat, 2^48); (43%nat, 287); (44%nat, 31);
       (45%nat, 2^48)]
      NoRegions [FA; (S + 160) / 2 ^ 3 + 2147450880; (S + 152) / 2 ^ 3 + 2147450880; S + 128; S + 148; S + 152;
                 S + 160; S + 168; (S + 148) / 2 ^ 3 + 2147450880; nxv; S + 140; nl; nd; S + 808]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1bd0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    24: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    22: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    21: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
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
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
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
    1: symF_cut_sc.
    33: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    32: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    31: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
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
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LOK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LOK" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia
                                           | match goal with |- ?G => idtac "G11-LOK" G end; fail])|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (13%bv : reg) ltac:(reflexivity)|]. split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (1%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G1-LOK" G end; fail])|].
    fr_done Hfr.
  Qed.

  (** LENS not built: ret, the reloads, .str.12, mode := BAD, the dispatch *)
  Lemma icl_lens_bad : forall rt, getr R 10 = zw rt -> 0 <= rt < 2 ^ 64 -> rt <> 0 ->
    0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 640 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> shz0 s6a_segs M ZP 112 -> cell s6a_segs M (FA + 224) 8 (ZP + 48) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_LR) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 rt))
                                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__12))
                               (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw lf /\ getr R' 28 = zw (S + 28)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa Hlf Hf DS AmS AmF Zs C432 C424 C240 C440 C472 C480 C456 C488 WS8 W296 FpF FpS FpSs.
    intros rt H10 Hrt Hrt0 HZ HZa DZS DZF AmZ Zz C224 WZ FpZ FpZs. pre. pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ. rewrite shadow_of_div in RZ. unfold SHB in RZ.
    unfold icl_LR, itab_D.
    symF_open s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [false; true; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 41%nat);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^64);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^60)]
      NoRegions [FA; rt; ZP + 48; f432; S + 8; lf; S + 28; S + 108; S + 56; (S + 8) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1bd0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    4: symF_cut_fb.
    3: symF_cut_vb.
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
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
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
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
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LBAD" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** DISTS built: ret := 0, mode := LEN_, reloads (not t2), s10 := frame 496; LEN_'s entry or the Z_TREES leave *)
  Lemma icl_dists_ok : forall fl x, getr R 10 = zw 0 -> 0 <= fl <= 6 -> 0 <= x < 2 ^ 64 ->
    cell s6a_segs M (FA + 232) 8 fl -> cell s6a_segs M (FA + 496) 8 x ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_DR) M s6a_rom)
                 (mkst R' (zw (if fl =? 6 then icl_VT else icl_LEN_))
                       (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 0)) (zw (S + 8)) (Z_to_le_bytes 4 16199)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw lf /\ getr R' 28 = zw (S + 28)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 26 = zw x
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 26; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa Hlf Hf DS AmS AmF Zs C432 C424 C240 C440 C472 C480 C456 C488 WS8 W296 FpF FpS FpSs.
    intros fl x H10 Hfl Hx C232 C496. pre. unfold icl_DR.
    destruct (Z.eqb_spec fl 6) as [E6 | N6]; unfold icl_VT, icl_LEN_.
    - symF_open s6a_segs (CFG [] [] [] [icl_VT; icl_LEN_] []) 40%nat [true; true; false]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 34%nat); RVal (EVar 35%nat);
         RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 0)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 7); (37%nat, 2^64);
         (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^64)]
        NoRegions [FA; (S + 8) / 2 ^ 3 + 2147450880; S + 8; f432; fl; lf; S + 28; S + 108; x]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2278))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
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
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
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
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOK6" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DOK6" T end; fail]|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
      fr_done Hfr.
    - symF_open s6a_segs (CFG [] [] [] [icl_VT; icl_LEN_] []) 40%nat [true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 34%nat); RVal (EVar 35%nat);
         RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 0)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 7); (37%nat, 2^64);
         (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^64)]
        NoRegions [FA; (S + 8) / 2 ^ 3 + 2147450880; S + 8; f432; fl; lf; S + 28; S + 108; x]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2278))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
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
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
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
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOKL" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DOKL" T end; fail]|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
      fr_done Hfr.
  Qed.

  (** DISTS not built: ret, .str.13, mode := BAD, reloads, the dispatch *)
  Lemma icl_dists_bad : forall rt, getr R 10 = zw rt -> 0 <= rt < 2 ^ 64 -> rt <> 0 ->
    0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 640 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> shz0 s6a_segs M ZP 112 -> cell s6a_segs M (FA + 224) 8 (ZP + 48) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_DR) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 rt))
                                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__13))
                               (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw lf /\ getr R' 28 = zw (S + 28)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS HSa Hlf Hf DS AmS AmF Zs C432 C424 C240 C440 C472 C480 C456 C488 WS8 W296 FpF FpS FpSs.
    intros rt H10 Hrt Hrt0 HZ HZa DZS DZF AmZ Zz C224 WZ FpZ FpZs. pre. pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ. rewrite shadow_of_div in RZ. unfold SHB in RZ.
    unfold icl_DR, itab_D.
    symF_open s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 16209); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^64);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^60)]
      NoRegions [FA; rt; ZP + 48; f432; S + 8; lf; S + 28; S + 108; S + 56; (S + 8) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2278))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    4: symF_cut_fb.
    3: symF_cut_vb.
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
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
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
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
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh1); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DBAD" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Ret.
End FXG.
