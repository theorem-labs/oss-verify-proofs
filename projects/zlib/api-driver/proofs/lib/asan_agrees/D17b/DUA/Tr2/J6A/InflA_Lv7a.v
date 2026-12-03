(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv7a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the return block (+0x4f20 .. ret;             ), real-stack case
   (frame 432 = 0, so a0 = 0): hbuf's shadow byte 4 := f8, the retired-frame magic 0x45e0360e at NF, then hbuf's eight
   shadow bytes := 0; a0 := s11 (rc); the callee-saved registers and ra reloaded from the save area at sp - 640; sp
   back; ret. The fake-frame case (a0 = the fake frame) is ia_lv7_fake's, later. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(*     (         ,          's InflA_En2a method): symexF's access goals first by the rng fact of the address's own
   base, lia over that fact alone (the engine's path tries every rng fact with lia over the whole context). A shadow_of
   address is rewritten to P / 2 ^ 3 + c first (IbFp6a's form). When nothing fits, symexF_acc's own path runs as before. *)
Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* ret clears bit 0 of an even return address *)
Lemma land_m2_even : forall x, 0 <= x -> x mod 2 = 0 -> Z.land x (-2) = x.
Proof.
  intros x Hx He. change (-2) with (Z.lnot (Z.ones 1)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2. pose proof (Z.div_mod x 2 ltac:(lia)). lia.
Qed.

(** the return block's stores on the real stack *)
Definition lv_memE (M : word -> option byte) (NF SH : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
    (zw (SH + 4)) (Z_to_le_bytes 1 (-8))) (zw NF) (Z_to_le_bytes 8 1172321806))
    (zw (SH + 4)) (Z_to_le_bytes 1 0)) (zw (SH + 5)) (Z_to_le_bytes 1 0)) (zw (SH + 6)) (Z_to_le_bytes 1 0))
    (zw (SH + 7)) (Z_to_le_bytes 1 0)) (zw SH) (Z_to_le_bytes 1 0)) (zw (SH + 1)) (Z_to_le_bytes 1 0))
    (zw (SH + 2)) (Z_to_le_bytes 1 0)) (zw (SH + 3)) (Z_to_le_bytes 1 0).

Section Lv7.
  Variables (M : word -> option byte) (R : bvmap 5 word) (sp NF rcu : Z)
            (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z).
  Variable RNG : footprint.
  Local Abbreviation SH := (shadow_of NF).
  Hypothesis H8 : getr R 8 = zw sp.
  Hypothesis H20 : getr R 24 = zw SH.
  Hypothesis H23 : getr R 25 = zw NF.
  Hypothesis H10 : getr R 10 = zw 0.
  Hypothesis H27 : getr R 23 = zw rcu.
  Hypothesis Hsp : 2 ^ 20 <= sp < 2 ^ 47.
  Hypothesis HNF : 2 ^ 20 <= NF < 2 ^ 47.
  Hypothesis Hrc : 0 <= rcu < 2 ^ 64.
  (* HNE-2 (       's pattern (A)): no Hra; the run ends at the jalr's target ra & -2, any ra *)
  Hypothesis Hv : Forall (fun x => 0 <= x < 2 ^ 64) [v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27].
  Hypothesis DNS : NF + 8 <= sp - 640 \/ sp <= NF.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmF : LayoutA.amem_rng (sp - 640) 640.
  Hypothesis C632 : cell s6a_segs M (sp + -8) 8 v1.
  Hypothesis C624 : cell s6a_segs M (sp + -16) 8 v8.
  Hypothesis C616 : cell s6a_segs M (sp + -24) 8 v9.
  Hypothesis C608 : cell s6a_segs M (sp + -32) 8 v18.
  Hypothesis C600 : cell s6a_segs M (sp + -40) 8 v19.
  Hypothesis C592 : cell s6a_segs M (sp + -48) 8 v20.
  Hypothesis C584 : cell s6a_segs M (sp + -56) 8 v21.
  Hypothesis C576 : cell s6a_segs M (sp + -64) 8 v22.
  Hypothesis C568 : cell s6a_segs M (sp + -72) 8 v23.
  Hypothesis C560 : cell s6a_segs M (sp + -80) 8 v24.
  Hypothesis C552 : cell s6a_segs M (sp + -88) 8 v25.
  Hypothesis C544 : cell s6a_segs M (sp + -96) 8 v26.
  Hypothesis C536 : cell s6a_segs M (sp + -104) 8 v27.
  Hypothesis WN : forall x : word, NF <= bv_unsigned x < NF + 8 -> M x <> None.
  Hypothesis WNs : forall x : word, SH <= bv_unsigned x < SH + 8 -> M x <> None.
  Hypothesis Rsv : rng RNG (sp - 640) 640.
  Hypothesis Rn : rng RNG NF 64.
  Hypothesis Rns : rng RNG SH 8.

  Lemma ia_lv7_real :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv6_E) M s6a_rom) (mkst R' (zw (Z.land v1 (-2))) (lv_memE M NF SH) s6a_rom)
      (* zlib 1.4 (                 ): v_n is restored into x_n (ra = x1, s0 .. s11 = x8, x9, x18 .. x27) *)
      /\ getr R' 1 = zw v1 /\ getr R' 2 = zw sp /\ getr R' 10 = zw rcu /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9
      /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19 /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21
      /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24 /\ getr R' 25 = zw v25
      /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
      /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    getr R' q = getr R q).
  Proof using H8 H20 H23 H10 H27 Hsp HNF Hrc Hv DNS AmN AmF C632 C624 C616 C608 C600 C592 C584 C576 C568 C560 C552
              C544 C536 WN WNs Rsv Rn Rns.
    pose proof (shadow_of_range NF ltac:(lia)) as RN. unfold SHB in RN.
    pose proof (LayoutA.shadow_apart_or NF 64 (sp - 640) 640 NF AmN AmF ltac:(lia)) as ANF.
    rewrite !Forall_cons_iff in Hv. destruct Hv as (B1 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26
                                                   & B27 & _).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DNS; hide ANF.
    unfold lv_memE, lv6_E. symex_pc_lit.
    symF_open s6a_segs (CFG [] [] [] [] []) 60%nat [true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
       RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat)]
      [(8, EVar 32%nat); (24, EVar 33%nat); (25, EVar 34%nat); (10, ELit 0); (23, EVar 36%nat)]
      [(32%nat, 2^47); (33%nat, 2^60); (34%nat, 2^47); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^64); (40%nat, 2^64); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64);
       (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64); (48%nat, 2^64); (49%nat, 2^64)]
      NoRegions [sp; SH; NF; 0; rcu; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4e88))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    (* acc: 23 conjuncts, sum 2.15 s u (round c6d); ranges of 7 from the last *)
    22-28: symF_go.
    15-21: symF_go.
    8-14: symF_go.
    6-7: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_sep.
    all: try side.
    all: try (lazymatch goal with |- zw (Z.land _ (-2)) = _ => rewrite land_m2_even by lia; reflexivity end).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-LV7" G end.
    exists R'. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-LV7" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv7.

(** the return block's stores on a fake frame NF: hbuf's shadow := f5 (stack-after-return), the frame's flag
    byte (its address at NF + 56) := 0 *)
Definition lv_memEF (M : word -> option byte) (NF SH flagp : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
    (zw (SH + 4)) (Z_to_le_bytes 1 (-8))) (zw NF) (Z_to_le_bytes 8 1172321806))
    (zw (SH + 4)) (Z_to_le_bytes 1 (-11))) (zw (SH + 5)) (Z_to_le_bytes 1 (-11))) (zw (SH + 6)) (Z_to_le_bytes 1 (-11)))
    (zw (SH + 7)) (Z_to_le_bytes 1 (-11))) (zw SH) (Z_to_le_bytes 1 (-11))) (zw (SH + 1)) (Z_to_le_bytes 1 (-11)))
    (zw (SH + 2)) (Z_to_le_bytes 1 (-11))) (zw (SH + 3)) (Z_to_le_bytes 1 (-11))) (zw flagp) (Z_to_le_bytes 1 0).

Section Lv7f.
  Variables (M : word -> option byte) (R : bvmap 5 word) (sp NF rcu flagp : Z)
            (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z).
  Variable RNG : footprint.
  Local Abbreviation SH := (shadow_of NF).
  Hypothesis H8 : getr R 8 = zw sp.
  Hypothesis H20 : getr R 24 = zw SH.
  Hypothesis H23 : getr R 25 = zw NF.
  Hypothesis H10 : getr R 10 = zw NF.
  Hypothesis H27 : getr R 23 = zw rcu.
  Hypothesis Hsp : 2 ^ 20 <= sp < 2 ^ 47.
  Hypothesis HNF : 2 ^ 20 <= NF < 2 ^ 47.
  Hypothesis Hfl : 0 <= flagp < 2 ^ 47.
  Hypothesis Hrc : 0 <= rcu < 2 ^ 64.
  (* HNE-2 (       's pattern (A)): no Hra; the run ends at the jalr's target ra & -2, any ra *)
  Hypothesis Hv : Forall (fun x => 0 <= x < 2 ^ 64) [v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27].
  Hypothesis DNS : NF + 64 <= sp - 640 \/ sp <= NF.
  Hypothesis DFS : flagp + 1 <= sp - 640 \/ sp <= flagp.
  Hypothesis DFN : flagp + 1 <= NF \/ NF + 64 <= flagp.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmF : LayoutA.amem_rng (sp - 640) 640.
  Hypothesis AmL : LayoutA.amem_rng flagp 1.
  Hypothesis C56 : cell s6a_segs M (NF + 56) 8 flagp.
  Hypothesis C632 : cell s6a_segs M (sp + -8) 8 v1.
  Hypothesis C624 : cell s6a_segs M (sp + -16) 8 v8.
  Hypothesis C616 : cell s6a_segs M (sp + -24) 8 v9.
  Hypothesis C608 : cell s6a_segs M (sp + -32) 8 v18.
  Hypothesis C600 : cell s6a_segs M (sp + -40) 8 v19.
  Hypothesis C592 : cell s6a_segs M (sp + -48) 8 v20.
  Hypothesis C584 : cell s6a_segs M (sp + -56) 8 v21.
  Hypothesis C576 : cell s6a_segs M (sp + -64) 8 v22.
  Hypothesis C568 : cell s6a_segs M (sp + -72) 8 v23.
  Hypothesis C560 : cell s6a_segs M (sp + -80) 8 v24.
  Hypothesis C552 : cell s6a_segs M (sp + -88) 8 v25.
  Hypothesis C544 : cell s6a_segs M (sp + -96) 8 v26.
  Hypothesis C536 : cell s6a_segs M (sp + -104) 8 v27.
  Hypothesis WN : forall x : word, NF <= bv_unsigned x < NF + 8 -> M x <> None.
  Hypothesis WNs : forall x : word, SH <= bv_unsigned x < SH + 8 -> M x <> None.
  Hypothesis WF : forall x : word, bv_unsigned x = flagp -> M x <> None.
  Hypothesis Rsv : rng RNG (sp - 640) 640.
  Hypothesis Rn : rng RNG NF 64.
  Hypothesis Rns : rng RNG SH 8.
  Hypothesis Rfl : rng RNG flagp 1.

  Lemma ia_lv7_fake :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv6_E) M s6a_rom) (mkst R' (zw (Z.land v1 (-2))) (lv_memEF M NF SH flagp) s6a_rom)
      (* zlib 1.4 (                 ): v_n is restored into x_n (ra = x1, s0 .. s11 = x8, x9, x18 .. x27) *)
      /\ getr R' 1 = zw v1 /\ getr R' 2 = zw sp /\ getr R' 10 = zw rcu /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9
      /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19 /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21
      /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24 /\ getr R' 25 = zw v25
      /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
      /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    getr R' q = getr R q).
  Proof using H8 H20 H23 H10 H27 Hsp HNF Hfl Hrc Hv DNS DFS DFN AmN AmF AmL C56 C632 C624 C616 C608 C600 C592
              C584 C576 C568 C560 C552 C544 C536 WN WNs WF Rsv Rn Rns Rfl.
    pose proof (shadow_of_range NF ltac:(lia)) as RN. unfold SHB in RN.
    assert (SN : NF + 64 <= SH \/ SH + 8 <= NF)
      by (clear - AmN HNF; unfold LayoutA.amem_rng, shadow_of, SHB, HIGHMEM_LO in *;
          rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    pose proof (LayoutA.shadow_apart_or NF 64 (sp - 640) 640 NF AmN AmF ltac:(lia)) as ANF.
    pose proof (LayoutA.shadow_apart_or NF 64 flagp 1 NF AmN AmL ltac:(lia)) as ANL.
    pose proof (LayoutA.shadow_apart_or NF 64 NF 64 NF AmN AmN ltac:(lia)) as ANN.
    rewrite !Forall_cons_iff in Hv. destruct Hv as (B1 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26
                                                   & B27 & _).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DNS; hide DFS; hide DFN; hide ANF; hide ANL;
      hide ANN; hide SN.
    unfold lv_memEF, lv6_E. symex_pc_lit.
    symF_open s6a_segs (CFG [] [] [] [] []) 60%nat [false]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
       RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
      [(8, EVar 32%nat); (24, EVar 33%nat); (25, EVar 34%nat); (10, EVar 34%nat); (23, EVar 36%nat)]
      [(32%nat, 2^47); (33%nat, 2^60); (34%nat, 2^47); (36%nat, 2^64); (37%nat, 2^47); (38%nat, 2^64);
       (39%nat, 2^64); (40%nat, 2^64); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64);
       (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64); (48%nat, 2^64); (49%nat, 2^64); (50%nat, 2^64)]
      NoRegions [sp; SH; NF; 0; rcu; flagp; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4e88))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    (* acc: 25 conjuncts, sum 2.81 s u (round c6d); ranges of 6 from the last *)
    25-30: symF_go.
    19-24: symF_go.
    13-18: symF_go.
    7-12: symF_go.
    6: symF_go.
    5: symF_cut_sok.
    (* sok: 14 conjuncts, sum 1.83 s u (round c6d); ranges of 5 from the last *)
    18: symF_go.
    17: symF_go.
    16: symF_go.
    15: symF_go.
    14: symF_go.
    9-13: symF_go.
    5-8: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_sep.
    all: try side.
    all: try (lazymatch goal with |- zw (Z.land _ (-2)) = _ => rewrite land_m2_even by lia; reflexivity end).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-LV7F" G end.
    exists R'. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-LV7F" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv7f.
End FXG.
