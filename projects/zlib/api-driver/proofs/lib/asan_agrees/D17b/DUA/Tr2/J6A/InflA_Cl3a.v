(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): decoded (+0x17e8). t4 = the index, a3 = here.bits, t1 = bits,
   s11 = have, a7 = state->have (i), a5 = nlen + ndist, a4 = have's shadow address; next is in frame 496 (t3 is
   stale after a PULL). here.val (its shadow byte first); val < 16: have's shadow byte (through a4), have := i + 1
   (frame 208), lens[i] := val (lens through frame 400), DROPBITS(here.bits) into s4 / s3, a7 := t4 := i + 1, the
   loop's check +0x1aa4 (t2 := s11, t3 := frame 496): back to the head +0x1710, else the loop's end +0x1b18.
   val >= 16: 16 (+0x18d0), 17 (+0x1868), 18 (+0x1938): t2 := here.bits + 2 / 3 / 7; enough bits (t1) to the
   repeat's body (+0x19c4 / +0x19a0 / +0x1a1c), else the repeat's PULL head (+0x18e4 / +0x1878 / +0x1948) with
   a1 := frame 496 (next; 16 also t4 := next) and t3 := t1.
   The 1.3.1 text: ASan inflate() G4, arm CODELENS (       ,           ): decoded (+0x1734) on the set-16 dsl ASan
   image, footprint form. here.val (its shadow byte first); val < 16: have's shadow byte (through a2), have := i + 1
   (frame 216), lens[i] := val (lens through frame 408, its shadow byte; the index as (i << 32) >> 31),
   DROPBITS(here.bits); the loop's check +0x19f0 (t2 := have, t3 := next): i + 1 < nlen + ndist back to the decode's
   head +0x1658, else the loop's end +0x1a64. val >= 16: 16 / 17 / 18's NEEDBITS(here.bits + 2 / 3 / 7): enough bits
   to the repeat's body (+0x18f0 / +0x1940 / +0x1964), else the repeat's PULL head (+0x1830 / +0x17c4 / +0x1898). *)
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

Definition iclHE2_C : cfg := CFG [] [] [] [icl_H; icl_E] [].
(* the repeats' bodies and PULL heads,            1.4 *)
Definition icl_R16 : Z := (addr! (AddrA.f_inflate + 0x19c4)).
Definition icl_P16 : Z := (addr! (AddrA.f_inflate + 0x18e4)).
Definition icl_R17 : Z := (addr! (AddrA.f_inflate + 0x19a0)).
Definition icl_P17 : Z := (addr! (AddrA.f_inflate + 0x1878)).
Definition icl_R18 : Z := (addr! (AddrA.f_inflate + 0x1a1c)).
Definition icl_P18 : Z := (addr! (AddrA.f_inflate + 0x1948)).

Section Val.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits ix cb i nn hve x : Z) (codes : Z -> Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 29 = zw ix.
  Hypothesis H16 : getr R 16 = zw (S + 1384).
  Hypothesis H13 : getr R 13 = zw cb.
  Hypothesis H6 : getr R 6 = zw bits.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H24 : getr R 27 = zw hve.
  Hypothesis H14 : getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H17 : getr R 17 = zw i.
  Hypothesis H15 : getr R 15 = zw nn.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hix : 0 <= ix < 1024.
  Hypothesis Hcb : 0 <= cb <= bits.
  Hypothesis Hb64 : bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hi : 0 <= i < nn.
  Hypothesis Hnn : nn <= 316.
  Hypothesis Hhve : 0 <= hve < 2 ^ 64.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis TAB : cells s6a_segs M (S + 1384) 4 4 1444 codes.
  Hypothesis C216 : cell s6a_segs M (FA + 208) 8 (S + 156).
  Hypothesis C408 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.   (*            1.4: next *)
  Hypothesis WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 1384 + ix * 2 ^ 2 + 2) ltac:(lia)) as RE;
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (ia_shadow_of_range (S + 168 + i * 2 ^ 1) ltac:(lia)) as RL;
    rewrite shadow_of_div in RE, R140, RL; unfold SHB in RE, R140, RL;
    pose proof (code_val_range (codes ix)) as Rv.

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
        apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac walk C dirs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs C 40%nat dirs rds
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (16, EVar 34%nat); (13, EVar 35%nat);
       (6, EVar 36%nat); (20, EVar 37%nat); (27, EVar 39%nat); (14, EVar 40%nat); (17, EVar 41%nat);
       (15, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 1024); (34%nat, 2^48); (35%nat, 64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^64); (40%nat, 2^60); (41%nat, 316); (42%nat, 317); (44%nat, 65536); (45%nat, 2^48);
       (46%nat, 2^48)]
      NoRegions [FA; ix; S + 1384; cb; bits; hold; x; hve; (S + 156) / 2 ^ 3 + 2147450880; i; nn; 0;
                 code_val (codes ix); S + 156; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x17e8))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac walk_open C dirs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs C 40%nat dirs rds
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (16, EVar 34%nat); (13, EVar 35%nat);
       (6, EVar 36%nat); (20, EVar 37%nat); (27, EVar 39%nat); (14, EVar 40%nat); (17, EVar 41%nat);
       (15, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 1024); (34%nat, 2^48); (35%nat, 64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^64); (40%nat, 2^60); (41%nat, 316); (42%nat, 317); (44%nat, 65536); (45%nat, 2^48);
       (46%nat, 2^48)]
      NoRegions [FA; ix; S + 1384; cb; bits; hold; x; hve; (S + 156) / 2 ^ 3 + 2147450880; i; nn; 0;
                 code_val (codes ix); S + 156; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x17e8))) M s6a_rom) R' HR Hfr Hms.

  Local Ltac rv HR r :=
    let A := fresh "A" in symex_reg HR r as A; rewrite A;
    first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia
          | match goal with |- ?G => idtac "GRV" r G end; fail].

  (** a literal: have := i + 1, lens[i] := val, the loop's check (t2 := s11, t3 := frame 496) *)
  Lemma icl_lit : code_val (codes ix) < 16 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom)
                 (mkst R' (zw (if i + 1 <? nn then icl_H else icl_E))
                       (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (i + 1)))
                               (zw (S + 168 + i * 2 ^ 1)) (Z_to_le_bytes 2 (code_val (codes ix)))) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb) /\ getr R' 19 = zw (bits - cb) /\ getr R' 17 = zw (i + 1)
      /\ getr R' 7 = zw hve /\ getr R' 28 = zw x
      /\ (forall q, reg_in q [7; 11; 17; 19; 20; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv. pre. unfold icl_D.
    destruct (Z.ltb_spec (i + 1) nn) as [Hlt | Hge]; unfold icl_H, icl_E.
    - walk_open iclHE2_C [false; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0);
         RVal (EVar 38%nat)].
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT0" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LIT0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | rewrite zalu_srl_small by lia; reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                    | match goal with |- ?G => idtac "G20-LIT0" G end; fail]|].
      split; [rv HR (19%bv : reg)|]. split; [rv HR (17%bv : reg)|]. split; [rv HR (7%bv : reg)|].
      split; [rv HR (28%bv : reg)|].
      fr_done Hfr.
    - walk_open iclHE2_C [false; false; false; false; false]
        [RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0);
         RVal (EVar 38%nat)].
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT1" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LIT1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | rewrite zalu_srl_small by lia; reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                    | match goal with |- ?G => idtac "G20-LIT1" G end; fail]|].
      split; [rv HR (19%bv : reg)|]. split; [rv HR (17%bv : reg)|]. split; [rv HR (7%bv : reg)|].
      split; [rv HR (28%bv : reg)|].
      fr_done Hfr.
  Qed.

  (** 16 with enough bits: t2 := here.bits + 2, the body *)
  Lemma icl_r16_go : code_val (codes ix) = 16 -> cb + 2 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_R16) M s6a_rom)
      /\ getr R' 7 = zw (cb + 2)
      /\ (forall q, reg_in q [7; 11; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_R16.
    walk_open (CFG [] [] [] [icl_R16] []) [false; true; true; true] [RVal (ELit 0); RVal (EVar 44%nat)].
    6: symF_cut_acc.
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r16_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r16_go" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. fr_done Hfr.
  Qed.

  (** 16 short: t2 := here.bits + 2, t4 := a1 := frame 496 (next), t3 := t1, the PULL's head *)
  Lemma icl_r16_pull : code_val (codes ix) = 16 -> bits < cb + 2 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_P16) M s6a_rom)
      /\ getr R' 7 = zw (cb + 2) /\ getr R' 11 = zw x /\ getr R' 29 = zw x /\ getr R' 28 = zw bits
      /\ (forall q, reg_in q [7; 11; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_P16.
    walk_open (CFG [] [] [] [icl_P16] []) [false; true; true; false]
      [RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 38%nat)].
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r16_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r16_pull" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. split; [rv HR (11%bv : reg)|]. split; [rv HR (29%bv : reg)|].
    split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

  (** 17 with enough bits: t2 := here.bits + 3, the body *)
  Lemma icl_r17_go : code_val (codes ix) = 17 -> cb + 3 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_R17) M s6a_rom)
      /\ getr R' 7 = zw (cb + 3)
      /\ (forall q, reg_in q [7; 11; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_R17.
    walk_open (CFG [] [] [] [icl_R17] []) [false; true; false; false; true] [RVal (ELit 0); RVal (EVar 44%nat)].
    6: symF_cut_acc.
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r17_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r17_go" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. fr_done Hfr.
  Qed.

  (** 17 short: t2 := here.bits + 3, a1 := frame 496 (next), t3 := t1, the PULL's head *)
  Lemma icl_r17_pull : code_val (codes ix) = 17 -> bits < cb + 3 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_P17) M s6a_rom)
      /\ getr R' 7 = zw (cb + 3) /\ getr R' 11 = zw x /\ getr R' 28 = zw bits
      /\ (forall q, reg_in q [7; 11; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_P17.
    walk_open (CFG [] [] [] [icl_P17] []) [false; true; false; false; false]
      [RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 38%nat)].
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r17_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r17_pull" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. split; [rv HR (11%bv : reg)|]. split; [rv HR (28%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** 18 with enough bits: t2 := here.bits + 7, the body *)
  Lemma icl_r18_go : 18 <= code_val (codes ix) -> cb + 7 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_R18) M s6a_rom)
      /\ getr R' 7 = zw (cb + 7)
      /\ (forall q, reg_in q [7; 11; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_R18.
    walk_open (CFG [] [] [] [icl_R18] []) [false; true; false; true; true] [RVal (ELit 0); RVal (EVar 44%nat)].
    6: symF_cut_acc.
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r18_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r18_go" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. fr_done Hfr.
  Qed.

  (** 18 short: t2 := here.bits + 7, a1 := frame 496 (next), t3 := t1, the PULL's head *)
  Lemma icl_r18_pull : 18 <= code_val (codes ix) -> bits < cb + 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_P18) M s6a_rom)
      /\ getr R' 7 = zw (cb + 7) /\ getr R' 11 = zw x /\ getr R' 28 = zw bits
      /\ (forall q, reg_in q [7; 11; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H16 H13 H6 H26 H24 H14 H17 H15 HFA HS HSa Hix Hcb Hb64 Hh Hi Hnn Hhve Hx DS AmS AmF Zs TAB
              C216 C408 C496 WS FpF FpS FpSs.
    intros Hv Hk. pre. unfold icl_D, icl_P18.
    walk_open (CFG [] [] [] [icl_P18] []) [false; true; false; true; false]
      [RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 38%nat)].
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try cl_side); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try cl_side. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r18_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r18_pull" T end; fail]|].
    split; [rv HR (7%bv : reg)|]. split; [rv HR (11%bv : reg)|]. split; [rv HR (28%bv : reg)|].
    fr_done Hfr.
  Qed.

End Val.
End FXG.
