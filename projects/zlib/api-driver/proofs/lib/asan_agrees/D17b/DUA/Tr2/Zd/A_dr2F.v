(* reloc14 2c4e8bc538bdb9b00c3e2bfa880e78bb *)
(*              (ASan deflate,                      item 5): [adrA_lm] = A_drF's lm_init head (adr_lm1), the
   __asan_memset of the hash head (A_dkitF.amsR) and A_drF's configuration row and match state (adr_lm2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (* addr! for the relabelled values *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_drStmt A_dkitF A_drF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
(*      step 3, text-local (A/B in one round, a09 a10: 43.6 -> 33.4 s u) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(*      speed (Ltac profile,       a5: 99.8 % of each transport is lia over the whole context, ~60 arithmetic facts with the
   WS / WH disjunctions). Most side goals are offsets inside one block (MU3: four ranges inside S), so lia first runs with
   EVERY Prop hypothesis cleared; then with the arithmetic facts only (minus the shadow facts when the goal names no
   shadow_of); the original full-context lia stays the last fallback, so a goal closes whenever it closed before. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac clear_props := repeat match goal with H : ?T |- _ => lazymatch type of T with Prop => clear H end end.
Local Ltac clear_nonarith :=
  repeat match goal with H : ?T |- _ => lazymatch type of T with Prop => tryif is_arithZ T then fail else clear H end end.
(* drA_geo holds six block-apartness disjunctions (+ WS / WH): lia split on all eight. Keep a disjunction only when EVERY Z
   variable it names occurs in the goal (a goal about an S cell and the hd range keeps hd-vs-S only). *)
Local Ltac clear_far_disj :=
  repeat match goal with
  | H : _ \/ _ |- ?G =>
      match goal with
      | v : Z |- _ =>
          lazymatch type of H with context [v] =>
            lazymatch G with context [v] => fail | _ => clear H end
          end
      end
  end.
(* the same, but the stack bound lo (found by drA_geo's first fact `lo + 48 + 4096 <= sp`, never named) counts as present:
   the frame / head cells against the stack need the stack-apartness disjunctions, which name lo *)
Local Ltac clear_far_disj_l l :=
  repeat match goal with
  | H : _ \/ _ |- ?G =>
      match goal with
      | v : Z |- _ =>
          tryif constr_eq v l then fail else
          lazymatch type of H with context [v] =>
            lazymatch G with context [v] => fail | _ => clear H end
          end
      end
  end.
Local Ltac lia3 :=
  first [ (clear_props; lia)
        | (clear_nonarith; clear_far_disj; lia)
        | (lazymatch goal with _ : ?l + 48 + 4096 <= _ |- _ => clear_nonarith; clear_far_disj_l l; lia end)
        | lia ].
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia3.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

Section Lm.
Context {rc : runConstT}.

Theorem adrA_lm_ok : adrA_lm.
Proof.
  unfold adrA_lm.
  intros MSR RNG F fc sp lo pv S hd hs wsz lv Q m jws jih jh jhl bs ml pm ma ss msx la pl mc mlz st gm nm jins jmt jsl
    x1 x8 x9 x18 x19 y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30
    y31 GEO FP ST MI RT SSTK FR CST CW CWS CH CM CI CSL HB HL CT SZP SZS SZH SZC AWIN WSR HSR LVR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & H0 & H8 & HM & HA & PS & HS & HP
                   & SI & PI & HI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RH & RHS & RCS & RWIN).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  (* the shadow ranges, as atoms *)
  pose proof (win_nshzG (sp - 48) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  (*       the side lias below first in a cleared context (Z.div_mod_to_equations generalizes every division in scope),
     the original whole-context tactic as the fallback *)
  assert (NS : Z.of_nat (nshz S 5968) = 746)
    by (rewrite (nshz_al S 5968) by (first [ (clear - S0 S8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]);
        reflexivity).
  assert (NC : Z.of_nat (nshz AddrA.d_configuration_table 160) = 20) by (vm_compute; reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 746 <= 17594333495296)
    by (first [ (clear - SR; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                 Z.div_mod_to_equations; lia)
              | (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ]).
  assert (SHH : 2147450880 <= shadow_of hd /\ shadow_of hd + Z.of_nat (nshz hd (2 * hs)) <= 17594333495296).
  { first [ (clear - HR HSR H0 H8; unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
             rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
          | (unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
             rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia) ]. }
  assert (SHC : shadow_of AddrA.d_configuration_table = addr! (shadow_of AddrA.d_configuration_table)) by (vm_compute; reflexivity).
  assert (SHW : 2147450880 <= shadow_of (sp - 48 - 4096) /\ shadow_of (sp - 48 - 4096) + 512 <= 17594333495296)
    by (first [ (clear - SP16 SPH SPL; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                 Z.div_mod_to_equations; lia)
              | (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ]).
  assert (SHW2 : addr! (shadow_of (AddrA.d_configuration_table + 160)) <= shadow_of (sp - 48 - 4096))
    by (first [ (clear - SP16 SPH SPL; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                 Z.div_mod_to_equations; lia)
              | (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ]).
  assert (WS :shadow_of S + 746 <= shadow_of (sp - 48 - 4096) \/ shadow_of (sp - 48 - 4096) + 512 <= shadow_of S).
  { pose proof (sh_apart_rng S 5968 (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SA LO; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WH : shadow_of hd + Z.of_nat (nshz hd (2 * hs)) <= shadow_of (sp - 48 - 4096)
               \/ shadow_of (sp - 48 - 4096) + 512 <= shadow_of hd).
  { pose proof (sh_apart_rng hd (2 * hs) (sp - 48 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - HA LO; lia)) as D.
    exact D. }
  rewrite EW in K.
  (* lm_init's head *)
  eapply adr_lm1;
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact CST | exact CW | exact CWS | exact CH | exact HL | exact SZP
    | exact SZS | exact SZH | exact WSR | exact HSR | ].
  intros m1 a3 a4 MU1 WM1 MI1 ST1 CWS1 CHL1.
  unfold drA_frame in FR. destruct FR as (jf & FR). unfold drA_ms in CM.
  trc FR MU1 WM1. trc CH MU1 WM1. trc CM MU1 WM1. trc CI MU1 WM1. trc CSL MU1 WM1. trc HB MU1 WM1.
  assert (CT1 : ro_cells psegs m1 (AddrA.d_configuration_table + 16 * lv) (cfgA_row lv))
    by (eapply ro_cells_transport; [exact CT| exact MU1| unfold cfgA_row; disj]).
  assert (SZS1 : shz0 psegs m1 S 5968) by (eapply shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (SZH1 : shz0 psegs m1 hd (2 * hs)) by (eapply shz0_transport; [exact SZH| exact MU1| disj]).
  assert (SZC1 : shz0 psegs m1 AddrA.d_configuration_table 160)
    by (eapply shz0_transport; [exact SZC| exact MU1| rewrite NC, SHC; disj]).
  assert (SST1 : stk_shz0 psegs m1 (sp - 48) 4096)
    by (unfold stk_shz0 in *; eapply shz0_transport; [exact SSTK| exact MU1| rewrite NW; disj]).
  pose proof (asan_win_wmono m m1 _ _ AWIN WM1) as AWIN1.
  assert (RT1 : rt_cellsA m1) by (eapply rt_cellsA_hiW; [exact RT| exact MU1| exact WM1|]; repeat constructor; cbn [fst]; lia).
  (* __asan_memset(hd, 0, 2 * (hs - 1)) *)
  pose proof (proj2 (stk_split psegs m1 lo (sp - 48 - 4096) (sp - 48) ST1 ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (sp - 48 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < 2 * (hs - 1) -> shz psegs m1 hd (2 * (hs - 1))
                                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m1 hd (2 * (hs - 1)))
    by (intros _; split;
        [exact (shz_sub m1 hd (2 * hs) hd (2 * (hs - 1))
                  (shz0_shz psegs m1 hd (2 * hs) ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ])
                     ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ]) SZH1)
                  ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ]) ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ])
                  ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ]) ltac:(first [ (clear - H0 H8 HR HSR; lia) | lia ]))
        | exact AWIN1]).
  assert (RSTKW : rng RNG (sp - 48 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RHD : rng RNG hd (2 * (hs - 1))) by (eapply rng_sub; [exact RH| lia| lia]).
  eapply (amsR MSR RNG Q _ F fc) with (spc := sp - 48) (D := hd) (c := 0) (n := 2 * (hs - 1)) (junk := jh);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact HB | exact SHZ1 | exact RT1 | exact MI1
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SST1 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; clear - HA LO; lia
    | exact RIMG | exact RSTKW | exact RHD | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 DC MU2 WM2 SZ2 MI2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in MU2, SZ2. rewrite NW in MU2.
  rewrite ret_pc_even by (unfold A_DR; lia).
  trc FR MU2 WM2. trc CH MU2 WM2. trc CM MU2 WM2. trc CI MU2 WM2. trc CSL MU2 WM2. trc CWS1 MU2 WM2. trc CHL1 MU2 WM2.
  assert (CT2 : ro_cells psegs m2 (AddrA.d_configuration_table + 16 * lv) (cfgA_row lv))
    by (eapply ro_cells_transport; [exact CT1| exact MU2| unfold cfgA_row; disj]).
  assert (SZS2 : shz0 psegs m2 S 5968) by (eapply shz0_transport; [exact SZS1| exact MU2| rewrite NS; disj]).
  assert (SZC2 : shz0 psegs m2 AddrA.d_configuration_table 160)
    by (eapply shz0_transport; [exact SZC1| exact MU2| rewrite NC, SHC; disj]).
  assert (ST2 : stk psegs m2 lo (sp - 48)) by (eapply stk_wmonoA; [exact ST1| lia| exact WM2]).
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  (* the configuration row and the match state *)
  eapply adr_lm2;
    [ exact GEO0 | exact FP0 | exact ST2 | exact MI2 | exact (ex_intro _ jf FR) | exact CH | exact CM | exact CI | exact CSL | exact CT2 | exact SZS2
    | exact SZC2 | exact LVR | ].
  intros m3 z11 z12 z13 z14 z15 z16 z17 MU3 WM3 MI3 ST3 CH3 CM3 CI3 CSL3.
  trc CWS1 MU3 WM3. trc CHL1 MU3 WM3. trc DC MU3 WM3.
  assert (SZ3 : stk_shz0 psegs m3 (sp - 48) 4096)
    by (unfold stk_shz0 in *; eapply shz0_transport; [exact SZ2| exact MU3| rewrite NW; disj]).
  assert (MU : munch [(sp - 48 - 4096, sp); (shadow_of (sp - 48 - 4096), shadow_of (sp - 48 - 4096) + 512);
                      (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964);
                      (hd, hd + 2 * hs)]
                     m m3).
  { eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]
                        | eapply munch_weaken; [| exact MU3]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx HSR; intuition lia. }
  pose proof (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM1 WM2) WM3) as WM.
  assert (RT3 : rt_cellsA m3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia).
  eapply K; [ exact MU | exact WM | exact MI3 | exact RT3 | exact ST3 | exact SZ3 | exact CWS1 | exact CH3 | exact CM3
            | exact CI3 | exact CSL3 | exact DC | exact CHL1 ].
Qed.

End Lm.
