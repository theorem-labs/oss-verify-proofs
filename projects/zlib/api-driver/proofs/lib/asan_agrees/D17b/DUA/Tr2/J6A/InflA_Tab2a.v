(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Tab2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, arm TABLE (       ,           ): the counts, +0xbf0 (                             r0). Through
   the frame slots 120 / 112 / 104 (&nlen, &ndist, &ncode), each store's shadow byte checked first: nlen = (hold & 31)
   + 257, ndist = ((hold >> 5) & 31) + 1, ncode = ((hold >> 10) & 15) + 4, hold >>= 14, bits -= 14; then the "too many"
   checks: BAD (+0x1bb4: msg through slot 224, mode := slot 488 = BAD, `j +0x46c`) or have := 0 (slot 216) and
   mode := LENLENS (slot 488 - 12, through t2 = S + 8, s6 = its shadow) and on to LENLENS's entry +0xcb0. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
Import ListNotations.
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base *)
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

(* the code points: LENLENS's entry, the dispatch *)
Definition itab_LL : Z := (addr! (AddrA.f_inflate + 0xc9c)).
Definition itab_D : Z := (addr! (AddrA.f_inflate + 0x46c)).
Definition iaLL_C : cfg := CFG [] [] [] [itab_LL] [].
Definition iaD_C : cfg := CFG [] [] [] [itab_D] [].

Section Cnt.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 14 <= bits < 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C120 : cell s6a_segs M (FA + 144) 8 (S + 148).
  Hypothesis C112 : cell s6a_segs M (FA + 136) 8 (S + 152).
  Hypothesis C104 : cell s6a_segs M (FA + 128) 8 (S + 144).
  Hypothesis C216 : cell s6a_segs M (FA + 208) 8 (S + 156).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 144) ltac:(lia)) as R128;
    pose proof (ia_shadow_of_range (S + 148) ltac:(lia)) as R132;
    pose proof (ia_shadow_of_range (S + 152) ltac:(lia)) as R136;
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    rewrite shadow_of_div in R128, R132, R136, R140, R8; unfold SHB in R128, R132, R136, R140, R8.

  (** the counts in range: to LENLENS's entry *)
  Lemma itab_cnt_ok : hold mod 2 ^ 5 <= 29 -> hold mod 2 ^ 10 / 2 ^ 5 < 30 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itab_E) M s6a_rom)
      (mkst R' (zw itab_LL)
         (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                         (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                                 (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                         (zw (S + 156)) (Z_to_le_bytes 4 0))
                 (zw (S + 8)) (Z_to_le_bytes 4 16197)) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ 14) /\ getr R' 19 = zw (bits - 14)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hn Hd. pre. unfold itab_E, itab_LL.
    symF_open s6a_segs iaLL_C 60%nat [true; true; true; true; true; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 34%nat); (19, EVar 35%nat); (1, EVar 33%nat);
       (30, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; S + 8; hold; bits; S + 148; S + 144; S + 152; S + 156; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xbd4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    31: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    all: try sh_rd.
    all: try sh_sep.
    all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CNT" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CNT" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | match goal with |- ?G => idtac "G26-CNT" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    fr_done Hfr.
  Qed.

  Local Ltac bad_side :=
    try sh_rd; try sh_sep;
    try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
           replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep);
    try side; try symexF_acc.

  (** a count out of range: "too many length or distance symbols", mode := BAD, back to the dispatch *)
  Lemma itab_cnt_bad : forall ZP x,
    29 < hold mod 2 ^ 5 \/ (hold mod 2 ^ 5 <= 29 /\ 30 <= hold mod 2 ^ 10 / 2 ^ 5) ->
    getr R 26 = zw x -> 0 <= x < 2 ^ 64 ->
    0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 640 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> shz0 s6a_segs M ZP 112 ->
    cell s6a_segs M (FA + 224) 8 (ZP + 48) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    (forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None) ->
    rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itab_E) M s6a_rom)
      (mkst R' (zw itab_D)
         (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                                 (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                                         (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                                 (zw (FA + 496)) (Z_to_le_bytes 8 x))
                         (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__8))
                 (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ 14) /\ getr R' 19 = zw (bits - 14)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros ZP x Hbad H21 Hx HZ HZa DZS DZF AmZ Zz C224 WZ WF FpZ FpZs. pre. unfold itab_E, itab_D.
    pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ. rewrite shadow_of_div in RZ. unfold SHB in RZ.
    destruct (Z_lt_le_dec 29 (hold mod 2 ^ 5)) as [B1|B1].
    - symF_open s6a_segs iaD_C 80%nat [true; true; true; false; true; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 34%nat); (19, EVar 35%nat); (1, EVar 33%nat);
         (30, EVar 40%nat); (26, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^64)]
        NoRegions [FA; S + 8; hold; bits; S + 148; S + 144; S + 152; 0; (S + 8) / 2 ^ 3 + 2147450880; ZP + 48; x]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xbd4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      21: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: symF_cut_sok.
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      1: symF_cut_sc.
      31: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      all: bad_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BAD1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      fr_done Hfr.
    - symF_open s6a_segs iaD_C 80%nat [true; true; true; true; false; true; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 34%nat); (19, EVar 35%nat); (1, EVar 33%nat);
         (30, EVar 40%nat); (26, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^64)]
        NoRegions [FA; S + 8; hold; bits; S + 148; S + 144; S + 152; 0; (S + 8) / 2 ^ 3 + 2147450880; ZP + 48; x]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xbd4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      21: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: symF_cut_sok.
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      1: symF_cut_sc.
      32: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      31: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (bad_side) end).
      all: bad_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD2" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BAD2" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      fr_done Hfr.
  Qed.
End Cnt.
End FXG.
