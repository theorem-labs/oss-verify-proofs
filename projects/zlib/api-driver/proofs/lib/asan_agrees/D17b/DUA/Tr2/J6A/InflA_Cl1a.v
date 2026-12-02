(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan, inflate + 0x165c): the entry stores next (s10) to frame 496, left
   (t4) to frame 112 and nlen's shadow address (s7) to frame 504; nlen through frame 144, ndist through frame 136, have
   through frame 208, lencode through frame 184, lenbits through frame 176 (each shadow byte checked); have >= nlen +
   ndist goes to the loop's end +0x1b18; else t0 := the mask, t2 := s11 (have), t3 := frame 496 (next), and the loop's
   head +0x1710. ra keeps S + 8 and is not read here. The 1.3.1 text follows.
   ASan inflate() G4, arm CODELENS (       ,           ): the entry and the decode on the set-16 dsl ASan image,
   footprint form. The entry (+0x1598): ra := t2 (&mode); nlen through frame 120, ndist through frame 112, have through
   frame 216 (each shadow byte checked; t1 / s11 / a2 keep the three shadow addresses); frames 8 / 0 / 16 := nlen's and
   ndist's shadow addresses and nlen; have >= nlen + ndist goes to the loop's end (+0x1a64); else lencode through frame
   192 and lenbits through frame 176 (shadow bytes checked), t0 := BITS(lenbits)'s mask (`sllw -1; not`), t2 := have,
   t3 := next, and the decode loop's head +0x1658. The decode: here = lencode[hold & t0] (its bits byte's shadow byte
   first); here.bits <= bits: decoded (+0x1734, t4 = the index, a3 = here.bits, t1 = bits); else the PULL's head
   +0x1698 (s5 := left, t5 := t1 := bits, s11 := a1 := next, s8 := have): have = 0 leaves (`j +0x49f8`); else the
   byte at next (its shadow byte), hold += byte << t5, the entry again, next++, t5 / t1 += 8, have--, s6 := frame 456
   (&mode's shadow), t6 := frame 480 (&head); short again: the head; else t5 := left, s5 := next, decoded. The J6BA
   twin is IbA_Cl1a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvDec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_Cl0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll4a.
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
(* symexF's fast path: try only the rng facts whose base occurs in the address; symex's raw BITSv form (zaluw) is
   left for the walk's idx pass and its second symexF_acc (IbA_Cl1a's hooks) *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.

(** BITS(lenbits)'s mask as the loop keeps it in t0 (unsigned) *)
Lemma imask_land : forall h n, 0 <= h < 2 ^ 64 -> 0 <= n < 32 -> Z.land (2 ^ n - 1) h = BITSv h n.
Proof.
  intros h n Hh Hn. rewrite Z.land_comm. replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. rewrite InflateInvDec.BITSv_mod by lia. reflexivity.
Qed.
Lemma imask_zw : forall n, 0 <= n < 32 -> zw (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) = zw (2 ^ n - 1).
Proof.
  intros n Hn. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot. rewrite <- Z.sub_1_r.
  apply bv_eq. rewrite !u_zw. pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)).
  assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  generalize dependent (2 ^ n). intros P HP1 HP2. Z.to_euclidean_division_equations; lia.
Qed.

(* the code points: the decode loop's head, decoded, the PULL's head, the loop's end, the PULL's leave site *)
Definition icl_H : Z := (addr! (AddrA.f_inflate + 0x1710)).
Definition icl_D : Z := (addr! (AddrA.f_inflate + 0x17e8)).
Definition icl_P : Z := (addr! (AddrA.f_inflate + 0x174c)).
Definition icl_E : Z := (addr! (AddrA.f_inflate + 0x1b18)).   (*            1.4: the loop's end *)
Definition icl_V : Z := (addr! (AddrA.f_inflate + 0x48e8)).
Definition iclHE_C : cfg := CFG [] [] [] [icl_H; icl_E] [].
Definition iclDP_C : cfg := CFG [] [] [] [icl_D; icl_P] [].
Definition iclV_C : cfg := CFG [] [] [] [icl_V] [].

(** the arm's entry *)
Section Go.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S x hv nl nd lb hve lft : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 29 = zw lft.   (*            1.4: left, saved to frame 112 *)
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H24 : getr R 27 = zw hve.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hhve : 0 <= hve < 2 ^ 64.
  Hypothesis Hlft : 0 <= lft < 2 ^ 64.
  Hypothesis Hhv : 0 <= hv <= 320.
  Hypothesis Hnl : 257 <= nl <= 286.
  Hypothesis Hnd : 1 <= nd <= 30.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C120 : cell s6a_segs M (FA + 144) 8 (S + 148).
  Hypothesis C112 : cell s6a_segs M (FA + 136) 8 (S + 152).
  Hypothesis C216 : cell s6a_segs M (FA + 208) 8 (S + 156).
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  Hypothesis Cnl : cell s6a_segs M (S + 148) 4 nl.
  Hypothesis Cnd : cell s6a_segs M (S + 152) 4 nd.
  Hypothesis Chv : cell s6a_segs M (S + 156) 4 hv.
  Hypothesis Clc : cell s6a_segs M (S + 120) 8 (S + 1384).
  Hypothesis Clb : cell s6a_segs M (S + 136) 4 lb.
  (*            1.4: the entry's three stores, frames 496 / 112 / 504 *)
  Hypothesis W0 : forall y : word, (FA + 112 <= bv_unsigned y < FA + 120) \/ (FA + 496 <= bv_unsigned y < FA + 512) ->
                  M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 148) ltac:(lia)) as R132;
    pose proof (ia_shadow_of_range (S + 152) ltac:(lia)) as R136;
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    rewrite shadow_of_div in R132, R136, R140, R104, R120; unfold SHB in R132, R136, R140, R104, R120.

  (*            1.4: the entry stores next (frame 496), left (frame 112), nlen's shadow address (frame 504), in that
     order *)
  Definition icl_go_mem : word -> option byte :=
    wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x))
                   (zw (FA + 112)) (Z_to_le_bytes 8 lft))
           (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)).

  (*            1.4, at the loop's head +0x1710: a5 = nlen + ndist, a7 = state->have, a6 = lencode, t0 = the mask,
     t2 = have (s11 keeps it), t3 = next (read back from frame 496), a4 = have's shadow address, s10 = ndist's
     shadow address, s7 = nlen's, a2 = nlen *)
  Lemma icl_go_loop : hv < nl + nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_A) M s6a_rom) (mkst R' (zw icl_H) icl_go_mem s6a_rom)
      /\ getr R' 15 = zw (nl + nd) /\ getr R' 17 = zw hv /\ getr R' 16 = zw (S + 1384)
      /\ getr R' 5 = zw (2 ^ lb - 1) /\ getr R' 7 = zw hve /\ getr R' 28 = zw x
      /\ getr R' 14 = zw ((S + 156) / 2 ^ 3 + 2147450880)
      /\ getr R' 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R' 12 = zw nl                            
      /\ (forall q, reg_in q [5; 7; 11; 12; 13; 14; 15; 16; 17; 23; 26; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H21 H24 HFA HS HSa Hx Hhve Hlft Hhv Hnl Hnd Hlb DS AmS AmF Zs C120 C112 C216 C192 C176 Cnl Cnd
              Chv Clc Clb W0 FpF FpS FpSs.
    intros Hlt. pre. unfold icl_A, icl_H, icl_go_mem.
    symF_open s6a_segs iclHE_C 60%nat [true; true; true; false; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 287); (39%nat, 2^48); (40%nat, 31); (41%nat, 321); (42%nat, 2^48); (43%nat, 2^48); (44%nat, 2^48);
       (45%nat, 16)]
      NoRegions [FA; lft; x; hve; S + 148; S + 152; nl; S + 156; nd; hv; S + 120; S + 136; S + 1384; lb]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x165c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    24: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    22: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    21: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    31: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep.
    all: try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep).
    all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CGL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CGL" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G15-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia
                  | match goal with |- ?G => idtac "G17-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A;
            first [apply imask_zw; lia | match goal with |- ?G => idtac "G5-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G28-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G14-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G26-CGL" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | f_equal; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G12-CGL" G end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma icl_go_exit : nl + nd <= hv ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_A) M s6a_rom) (mkst R' (zw icl_E) icl_go_mem s6a_rom)
      /\ getr R' 15 = zw (nl + nd) /\ getr R' 17 = zw hv
      /\ getr R' 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R' 12 = zw nl                            
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 16; 17; 23; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H21 H24 HFA HS HSa Hx Hhve Hlft Hhv Hnl Hnd Hlb DS AmS AmF Zs C120 C112 C216 Cnl Cnd Chv W0
              FpF FpS FpSs.
    intros Hge. pre. unfold icl_A, icl_E, icl_go_mem.
    symF_open s6a_segs iclHE_C 60%nat [true; true; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 287); (39%nat, 2^48); (40%nat, 31); (41%nat, 321)]
      NoRegions [FA; lft; x; hve; S + 148; S + 152; nl; S + 156; nd; hv] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x165c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep)); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep.
    all: try (match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep).
    all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CGX" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CGX" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G15-CGX" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (17%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia
                  | match goal with |- ?G => idtac "G17-CGX" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                  | match goal with |- ?G => idtac "G26-CGX" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | f_equal; rewrite ?Z.mod_small by lia; lia
                  | match goal with |- ?G => idtac "G12-CGX" G end; fail]|].
    fr_done Hfr.
  Qed.
End Go.
End FXG.
