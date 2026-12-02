(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Mt1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the MATCH arm (+0x38d4; g-residue's
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
               ), machine level, in InflA_Lit1a's footprint form:
   - iamt_leave: left = 0: `j +0x4a3c`, LIT's leave tail: s11 := ret (frame 296), &next_out's shadow checked (frame
     368), to pca_leave;
   - iamt_body / iamt_back: one byte of the copy loop (+0x3a60 .. +0x3aa0, every shadow case) and its back-edge
     (InflA_Mt2a.iamt_loop runs them by the bytes left);
   - iamt_post: after the loop (+0x3ac0) to the dispatch head (put to frame 448, left -= copy, length 0 -> LEN);
   - iamt_join: +0x3a30 -> the loop head (copy := min(copy, left), length -= copy);
   - iamt_pre_out / iamt_pre_win / iamt_pre_bad: from the arm's entry (left <> 0) to the join (from the output; from
     the window, wnext split, copy := min(copy, length)) or, too far back, msg + mode BAD to the dispatch head. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
(*                step 3 (proof search only): this text's lia is LiaFastL.lia_fast (         ed.4) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
(* regv through a zero-extension's mod *)
Local Ltac regm HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?szwrap32_small, ?szwrap64_small by lia; rewrite ?(Z.mod_small _ (2 ^ 32)) by lia;
  first [reflexivity | f_equal; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition iamtL_C : cfg := CFG [] [] [] [pca_leave] [].

Section Mt.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP P0 NO put left len retu : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HP : 0 < P0.
  Hypothesis HPN' : P0 + NO < 2 ^ 63.
  Hypothesis Hput : 0 <= put.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hpl : put + left = NO.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  (** left = 0: to inf_leave with s11 = ret *)
  Lemma iamt_leave : left = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw retu /\ (forall q, reg_in q [11; 14; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H25 HFA HS HZ HP HPN' Hput Hl Hpl Hret AmF AmZ ZZ C296 C368 Rf Rz Rzsh.
    intros L0.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C368' : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; exact C368).
    unfold SHB in H25.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold pca_leave. symex_pc_lit.
    symF_open s6a_segs iamtL_C 20%nat [false; true]
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (29, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; left; retu; (ZP + 24) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3810))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6-8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: symF_cut_sok.
    5-6: (symF_go; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: symF_cut_fb.
    3: symF_cut_vb.
    3-10: (symF_go; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: symF_cut_pins.
    2-4: (symF_go; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    1: symF_cut_sc.
    1-5: (symF_go; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMTL" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Mt.

(** the copy loop (+0x3a60 .. +0x3aa4): a1 = a4 = from, a2 = a7 = put, a6 = the bytes left; each byte's shadow is
    checked at from and at put (a partial granule rechecked at +0x3aa8 / +0x3ab4), then *put++ = *from++ *)
Definition ia_MLOOP : Z := (addr! (AddrA.f_inflate + 0x3994)).   (* the loop's head *)
Definition ia_MBR : Z := (addr! (AddrA.f_inflate + 0x39d4)).     (* bnez a6, back to the head *)
Definition ia_MOUT : Z := (addr! (AddrA.f_inflate + 0x39f4)).    (* after the loop: put to frame 448 *)
Definition iamtB_C : cfg := CFG [] [] [] [ia_MBR] [].
Definition iamtK_C : cfg := CFG [] [] [] [ia_MLOOP; ia_MOUT] [].

Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (F Q n b kF kQ : Z).
  Variable RNG : footprint.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis H11 : getr R 11 = zw F.
  Hypothesis H14 : getr R 14 = zw F.
  Hypothesis H12 : getr R 12 = zw Q.
  Hypothesis H17 : getr R 17 = zw Q.
  Hypothesis H16 : getr R 16 = zw n.
  Hypothesis HF : 0 <= F < 2 ^ 47.
  Hypothesis HQ : 0 <= Q < 2 ^ 47.
  Hypothesis Hn : 1 <= n < 2 ^ 31.
  Hypothesis Hb : 0 <= b < 2 ^ 8.
  Hypothesis CF : cell s6a_segs M F 1 b.
  Hypothesis SF : exists bs, rdn s6a_segs M (zw (F / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kF.
  Hypothesis OF : addr_ok F kF.
  Hypothesis KF : 0 <= kF < 8.
  Hypothesis SQ : exists bs, rdn s6a_segs M (zw (Q / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kQ.
  Hypothesis OQ : addr_ok Q kQ.
  Hypothesis KQ : 0 <= kQ < 8.
  Hypothesis WQ : forall x : word, Q <= bv_unsigned x < Q + 1 -> M x <> None.
  Hypothesis RF1 : rng RNG F 1.
  Hypothesis RQ1 : rng RNG Q 1.
  Hypothesis RFs : rng RNG (F / 2 ^ 3 + 2147450880) 1.
  Hypothesis RQs : rng RNG (Q / 2 ^ 3 + 2147450880) 1.

  (** one byte: from the head to the back edge's test *)
  Lemma iamt_body :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ia_MLOOP) M s6a_rom)
                 (mkst R' (zw ia_MBR) (wbytes M (zw Q) (Z_to_le_bytes 1 b)) s6a_rom)
      /\ getr R' 11 = zw (F + 1) /\ getr R' 14 = zw (F + 1) /\ getr R' 12 = zw (Q + 1) /\ getr R' 17 = zw (Q + 1)
      /\ getr R' 16 = zw (n - 1) /\ getr R' 6 = zw (Q + 1)
      (*            1.4: the partial-granule recheck at put writes t2 (+0x39e8 and t2,a2,7), as at 1.3.1 *)
      /\ (forall q, reg_in q [5; 6; 7; 11; 12; 14; 16; 17]%bv = false -> getr R' q = getr R q).
  Proof using H25 H11 H14 H12 H17 H16 HF HQ Hn Hb CF SF OF KF SQ OQ KQ WQ RF1 RQ1 RFs RQs.
    unfold ia_MLOOP, ia_MBR. symex_pc_lit.
    destruct (Z.eq_dec kF 0) as [EF|NF]; destruct (Z.eq_dec kQ 0) as [EQ|NQ].
    - subst kF kQ.
      symF_open s6a_segs iamtB_C 24%nat [false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8)]
        NoRegions [F; Q; n; b]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-10: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-5: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB00" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - subst kF. pose proof (addr_slow1 Q kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      symF_open s6a_segs iamtB_C 26%nat [false; true; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8)]
        NoRegions [F; Q; n; b; kQ]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-12: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-6: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB01" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - subst kQ. pose proof (addr_slow1 F kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      symF_open s6a_segs iamtB_C 26%nat [true; true; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8)]
        NoRegions [F; Q; n; b; kF]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-12: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-6: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB10" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 F kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      pose proof (addr_slow1 Q kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      symF_open s6a_segs iamtB_C 28%nat [true; true; true; true]
        [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8); (37%nat, 8)]
        NoRegions [F; Q; n; b; kF; kQ]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-14: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-7: (symF_go; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB11" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
  Qed.
End Trip.

(** the back edge: a6 <> 0 to the head, a6 = 0 out of the loop (`j +0x3ac0`); nothing else moves *)
Lemma iamt_back : forall (M : word -> option byte) (R : bvmap 5 word) (n : Z) (RNG : footprint),
  getr R 16 = zw n -> 0 <= n < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ia_MBR) M s6a_rom)
               (mkst R' (zw (if n =? 0 then ia_MOUT else ia_MLOOP)) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R n RNG H16 Hn. unfold ia_MBR, ia_MOUT, ia_MLOOP.
  destruct (Z.eqb_spec n 0) as [E0|N0]; cbv iota; symex_pc_lit.
  - subst n.
    symF_open s6a_segs iamtK_C 10%nat [false] (@nil (option expr)) [(16, ELit 0)] (@nil (nat * Z))
      NoRegions (@nil Z) NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x39d4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    5: symF_cut_sok.
    4: symF_cut_fb.
    3: symF_cut_vb.
    2: symF_cut_pins.
    2: (symF_go; (try side)).
    1: symF_cut_sc.
    1: (symF_go; (try side)).
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMK0" G end.
    exists R'. split; [hms Hms|]. intros q. apply Hfr. destruct q; reflexivity.
  - symF_open s6a_segs iamtK_C 9%nat [true] (@nil (option expr)) [(16, EVar 32%nat)] [(32%nat, 2^31)]
      NoRegions [n] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x39d4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    5: symF_cut_sok.
    4: symF_cut_fb.
    3: symF_cut_vb.
    3-4: (symF_go; (try side)).
    2: symF_cut_pins.
    2: (symF_go; (try side)).
    1: symF_cut_sc.
    1: (symF_go; (try side)).
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMK1" G end.
    exists R'. split; [hms Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Definition iamtD_C : cfg := CFG [] [] [] [pca_disp] [].

(** after the loop (+0x3ac0): put' to frame 448, left -= copy (t5), t2 := &mode (s11); length = 0 -> mode := LEN *)
Section Post.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S P0 put' left cp len' : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H6 : getr R 6 = zw (P0 + put').
  Hypothesis H15 : getr R 15 = zw ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H13 : getr R 13 = zw cp.
  (*            1.4: ra holds S + 8 (the loop home); the code reloads t2 := frame 480 = S + 56 (+0x3a08) where 1.3.1
     copied t2 := s11 = S + 8 *)
  Hypothesis H27 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HP : 0 < P0 + put' < 2 ^ 63.
  Hypothesis Hl : 0 <= cp <= left /\ left < 2 ^ 31.
  Hypothesis Hlen : 0 <= len' < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len'.
  Hypothesis W448 : forall x : word, FA + 424 <= bv_unsigned x < FA + 432 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition mt_post_mem : word -> option BvBase.byte :=
    let M1 := wbytes M (zw (FA + 424)) (Z_to_le_bytes 8 (P0 + put')) in
    if len' =? 0 then wbytes M1 (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -9)) else M1.

  Lemma iamt_post :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ia_MOUT) M s6a_rom) (mkst R' (zw pca_disp) mt_post_mem s6a_rom)
      /\ getr R' 29 = zw (left - cp) /\ getr R' 7 = zw (S + 56)
      /\ (forall q, reg_in q [7; 11; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H6 H15 H28 H30 H13 H27 H22 H25 C480 HFA HS HP Hl Hlen DSF AmF AmS ZS C488 CL W448 W8 Rf Rs Rsh.
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ia_MOUT, pca_disp, mt_post_mem. symex_pc_lit.
    destruct (Z.eqb_spec len' 0) as [E0|N0]; cbv iota.
    - subst len'.
      symF_open s6a_segs iamtD_C 20%nat [false; true; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (6, EVar 33%nat); (15, EAdd (EVar 34%nat) (ELit 2147450880)); (31, EVar 35%nat);
         (29, EVar 36%nat); (13, EVar 37%nat); (1, EVar 38%nat); (30, EAdd (EVar 39%nat) (ELit 2147450880));
         (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^31); (37%nat, 2^31);
         (38%nat, 2^48); (39%nat, 2^57); (40%nat, 2^15); (41%nat, 2^48)]
        NoRegions [FA; P0 + put'; (S + 108) / 2 ^ 3; S + 108; left; cp; S + 8; (S + 8) / 2 ^ 3; BAD; S + 56]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x39f4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-11: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-22: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-10: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-11: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (unfold BAD; lia).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMP0" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (29%bv : reg)|]. split; [regv HR (7%bv : reg)|].
      fr_done Hfr.
    - symF_open s6a_segs iamtD_C 20%nat [false; false]
        [RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (6, EVar 33%nat); (15, EAdd (EVar 34%nat) (ELit 2147450880)); (31, EVar 35%nat);
         (29, EVar 36%nat); (13, EVar 37%nat); (1, EVar 38%nat); (30, EAdd (EVar 39%nat) (ELit 2147450880));
         (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^31); (37%nat, 2^31);
         (38%nat, 2^48); (39%nat, 2^57); (40%nat, 2^31); (41%nat, 2^48)]
        NoRegions [FA; P0 + put'; (S + 108) / 2 ^ 3; S + 108; left; cp; S + 8; (S + 8) / 2 ^ 3; len'; S + 56]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x39f4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-8: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-22: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-10: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-7: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMP1" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (29%bv : reg)|]. split; [regv HR (7%bv : reg)|].
      fr_done Hfr.
  Qed.
End Post.

(** the join (+0x3a30, both sources): copy := min(copy, left), length -= copy (behind its shadow check), the loop's
    registers a1 = a4 = from, a2 = a7 = put, a6 = a3 = copy *)
Definition ia_MJOIN : Z := (addr! (AddrA.f_inflate + 0x3964)).
Definition iamtJ_C : cfg := CFG [] [] [] [ia_MLOOP] [].

Section Join.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S fa pp left c0 len : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H13 : getr R 13 = zw c0.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H14 : getr R 14 = zw fa.
  Hypothesis H17 : getr R 17 = zw pp.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hfa : 0 <= fa < 2 ^ 63.
  Hypothesis Hpp : 0 <= pp < 2 ^ 63.
  Hypothesis Hc : 1 <= c0 <= len /\ len < 2 ^ 31.
  Hypothesis Hl : 1 <= left < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition mt_cp : Z := if c0 <? left then c0 else left.

  Lemma iamt_join :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ia_MJOIN) M s6a_rom)
                 (mkst R' (zw ia_MLOOP) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - mt_cp))) s6a_rom)
      /\ getr R' 11 = zw fa /\ getr R' 14 = zw fa /\ getr R' 12 = zw pp /\ getr R' 17 = zw pp
      /\ getr R' 16 = zw mt_cp /\ getr R' 13 = zw mt_cp /\ getr R' 15 = zw ((S + 108) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 12; 13; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof using H9 H13 H30 H14 H17 H28 H25 HFA HS Hfa Hpp Hc Hl DSF AmF AmS ZS C504 CL W92 Rf Rs Rsh.
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ia_MJOIN, ia_MLOOP, mt_cp. symex_pc_lit.
    destruct (Z.ltb_spec c0 left) as [LT|GE]; cbv iota.
    - symF_open s6a_segs iamtJ_C 20%nat [true; false]
        [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (13, EVar 33%nat); (29, EVar 34%nat); (14, EVar 35%nat); (17, EVar 36%nat);
         (31, EVar 37%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^48);
         (38%nat, 2^57); (39%nat, 2^31)]
        NoRegions [FA; c0; left; fa; pp; S + 108; (S + 108) / 2 ^ 3; len]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3964))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-8: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-18: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-8: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-5: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMJ0" G end.
      rewrite szwrap32_small in Hms by lia. exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (13%bv : reg)|].
      split; [regv HR (15%bv : reg)|].
      fr_done Hfr.
    - symF_open s6a_segs iamtJ_C 20%nat [false; false]
        [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (13, EVar 33%nat); (29, EVar 34%nat); (14, EVar 35%nat); (17, EVar 36%nat);
         (31, EVar 37%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^48);
         (38%nat, 2^57); (39%nat, 2^31)]
        NoRegions [FA; c0; left; fa; pp; S + 108; (S + 108) / 2 ^ 3; len]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3964))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-8: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-18: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-8: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-5: (symF_go; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMJ1" G end.
      rewrite szwrap32_small in Hms by lia. exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (13%bv : reg)|].
      split; [regv HR (15%bv : reg)|].
      fr_done Hfr.
  Qed.
End Join.

(** before the join (+0x38d4, left <> 0): s11 := &mode, offset / out / put and the window fields' addresses loaded,
    next to frame 496; then copy = out - left against offset:
    - offset <= copy: from the output, from = put - offset, copy = length (+0x3994);
    - else copy := offset - copy; whave < copy (sane is 1): strm->msg := "invalid distance too far back", mode := BAD,
      to the dispatch head (+0x3954 .. +0x3b80);
    - else from the window: wnext < copy -> copy -= wnext, from = window + (wsize - copy) (+0x39c8); else
      from = window + (wnext - copy) (+0x39ec); copy := min(copy, length) (+0x3a1c) *)
Definition IA_MSG_FB : Z := AddrA.d_inflate____str__16.   (* .str.16, "invalid distance too far back";               STATEMENT edit (to           ): the 11-15 literal -> its AddrA name, same string in the r2 ELF (               ) *)
Definition mt_wsel (cw wnext wsize : Z) : Z * Z :=
  if wnext <? cw then (cw - wnext, wsize - (cw - wnext)) else (cw, wnext - cw).
Definition mt_clamp (len c : Z) : Z := if len <? c then len else c.
Definition iamtP_C : cfg := CFG [] [] [] [ia_MJOIN; pca_disp] [].

Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word)
    (FA S ZP nx off out pp left len whave wnext wsize WB : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hoff : 1 <= off <= 32768.
  Hypothesis Hout : 0 <= out - left < 2 ^ 31 /\ out < 2 ^ 32.
  Hypothesis Hl : 1 <= left < 2 ^ 31.
  Hypothesis Hpp : off <= pp < 2 ^ 63.
  Hypothesis Hlen : 0 <= len < 2 ^ 31.
  Hypothesis Hwin : 0 <= whave <= wsize /\ 0 <= wnext <= wsize /\ wsize < 2 ^ 31.
  Hypothesis HWB : 0 <= WB < 2 ^ 47.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C208 : cell s6a_segs M (FA + 200) 8 (S + 112).
  Hypothesis C376 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 pp.
  Hypothesis C152 : cell s6a_segs M (FA + 152) 8 (S + 76).
  Hypothesis C144 : cell s6a_segs M (FA + 48) 8 (S + 80).
  Hypothesis C136 : cell s6a_segs M (FA + 160) 8 (S + 7160).
  Hypothesis C128 : cell s6a_segs M (FA + 40) 8 (S + 88).
  Hypothesis C256 : cell s6a_segs M (FA + 248) 8 (S + 72).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis COF : cell s6a_segs M (S + 112) 4 off.
  Hypothesis CWH : cell s6a_segs M (S + 76) 4 whave.
  Hypothesis CWN : cell s6a_segs M (S + 80) 4 wnext.
  Hypothesis CWS : cell s6a_segs M (S + 72) 4 wsize.
  Hypothesis CSN : cell s6a_segs M (S + 7160) 4 1.
  Hypothesis CWB : cell s6a_segs M (S + 88) 8 WB.
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Definition mt_pre_mem : word -> option BvBase.byte := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 nx).
  Definition mt_bad_mem : word -> option BvBase.byte :=
    wbytes (wbytes mt_pre_mem (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_FB)) (zw (S + 8)) (Z_to_le_bytes 4 BAD).

  Local Ltac pre_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs iamtP_C 60%nat brs rds
      [(9, EVar 32%nat); (29, EVar 33%nat); (1, EVar 34%nat); (31, EVar 35%nat); (26, EVar 36%nat);
       (21, ELit 2147450880); (30, EAdd (EVar 54%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^48);
       (38%nat, 32769); (39%nat, 2^32); (40%nat, 2^63); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^48);
       (44%nat, 2^48); (45%nat, 2^57); (46%nat, 2^31); (47%nat, 2^31); (48%nat, 2^31); (49%nat, 2^48);
       (50%nat, 2^31); (51%nat, 2^47); (52%nat, 2^48); (53%nat, 2^15); (54%nat, 2^57)]
      NoRegions [FA; left; S + 8; S + 108; nx; S + 112; off; out; pp; S + 76; S + 80; S + 7160; S + 88;
                 (S + 108) / 2 ^ 3; len; whave; wnext; S + 72; wsize; WB; ZP + 48; BAD; (S + 8) / 2 ^ 3]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3810))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  Local Ltac pre_run_open brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs iamtP_C 60%nat brs rds
      [(9, EVar 32%nat); (29, EVar 33%nat); (1, EVar 34%nat); (31, EVar 35%nat); (26, EVar 36%nat);
       (21, ELit 2147450880); (30, EAdd (EVar 54%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^48);
       (38%nat, 32769); (39%nat, 2^32); (40%nat, 2^63); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^48);
       (44%nat, 2^48); (45%nat, 2^57); (46%nat, 2^31); (47%nat, 2^31); (48%nat, 2^31); (49%nat, 2^48);
       (50%nat, 2^31); (51%nat, 2^47); (52%nat, 2^48); (53%nat, 2^15); (54%nat, 2^57)]
      NoRegions [FA; left; S + 8; S + 108; nx; S + 112; off; out; pp; S + 76; S + 80; S + 7160; S + 88;
                 (S + 108) / 2 ^ 3; len; whave; wnext; S + 72; wsize; WB; ZP + 48; BAD; (S + 8) / 2 ^ 3]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3810))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac pre_run_post :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Local Ltac pre_open :=
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504);
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DZF; hide DZS.

  (** from the output *)
  Lemma iamt_pre_out : off <= out - left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw len /\ getr R' 14 = zw (pp - off) /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros GE. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold ia_MJOIN, mt_pre_mem. symex_pc_lit.
    (*            1.4 (+0x3818): ra keeps S + 8 (no mv s11,t2); the entry loads only &sane (160) and &whave (152),
       and the window path loads &wnext (48), &wsize (248) and &window (40) when it needs them *)
    pre_run_open [true; false; true; false]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 46%nat)].
    6: symF_cut_acc.
    11-16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    6-10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    5: symF_cut_sok.
    9-10: (symF_go; (pre_run_post)).
    7-8: (symF_go; (pre_run_post)).
    5-6: (symF_go; (pre_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    34-48: (symF_go; (pre_run_post)).
    19-33: (symF_go; (pre_run_post)).
    4-18: (symF_go; (pre_run_post)).
    3: (symF_go; (pre_run_post)).
    2: symF_cut_pins.
    2-8: (symF_go; (pre_run_post)).
    1: symF_cut_sc.
    12-16: (symF_go; (pre_run_post)).
    7-11: (symF_go; (pre_run_post)).
    2-6: (symF_go; (pre_run_post)).
    1: (symF_go; (pre_run_post)).
    all: pre_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPO" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (13%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (17%bv : reg)|].
    split; [regv HR (1%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** too far back *)
  Lemma iamt_pre_bad : out - left < off -> whave < off - (out - left) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw pca_disp) mt_bad_mem s6a_rom)
      /\ getr R' 1 = zw (S + 8)
      /\ (forall q, reg_in q [5; 6; 1; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold pca_disp, mt_bad_mem, mt_pre_mem, IA_MSG_FB. symex_pc_lit.
    pre_run_open [true; false; false; false; false; false; false; true; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (EVar 47%nat); RVal (ELit 0); RVal (ELit 1); RVal (EVar 52%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 53%nat)].
    6: symF_cut_acc.
    20-23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    16-19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    12-15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    8-11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    6-7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
    5: symF_cut_sok.
    18: (symF_go; (pre_run_post)).
    17: (symF_go; (pre_run_post)).
    16: (symF_go; (pre_run_post)).
    15: (symF_go; (pre_run_post)).
    14: (symF_go; (pre_run_post)).
    13: (symF_go; (pre_run_post)).
    12: (symF_go; (pre_run_post)).
    11: (symF_go; (pre_run_post)).
    10: (symF_go; (pre_run_post)).
    9: (symF_go; (pre_run_post)).
    8: (symF_go; (pre_run_post)).
    7: (symF_go; (pre_run_post)).
    6: (symF_go; (pre_run_post)).
    5: (symF_go; (pre_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    34-48: (symF_go; (pre_run_post)).
    19-33: (symF_go; (pre_run_post)).
    4-18: (symF_go; (pre_run_post)).
    3: (symF_go; (pre_run_post)).
    2: symF_cut_pins.
    2-8: (symF_go; (pre_run_post)).
    1: symF_cut_sc.
    30-32: (symF_go; (pre_run_post)).
    27-29: (symF_go; (pre_run_post)).
    24-26: (symF_go; (pre_run_post)).
    21-23: (symF_go; (pre_run_post)).
    18-20: (symF_go; (pre_run_post)).
    15-17: (symF_go; (pre_run_post)).
    12-14: (symF_go; (pre_run_post)).
    9-11: (symF_go; (pre_run_post)).
    6-8: (symF_go; (pre_run_post)).
    3-5: (symF_go; (pre_run_post)).
    1-2: (symF_go; (pre_run_post)).
    all: pre_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPB" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (1%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** from the window *)
  (*                Qed split (proof only): iamt_pre_win from four part lemmas, one per branch (each Qed re-checks one
     walk); the statement of iamt_pre_win is unchanged *)
  Lemma iamt_pre_win_pA : out - left < off -> off - (out - left) <= whave -> wnext < off - (out - left) -> off - (out - left) - wnext < len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw (mt_clamp len (fst (mt_wsel (off - (out - left)) wnext wsize)))
      /\ getr R' 14 = zw (WB + snd (mt_wsel (off - (out - left)) wnext wsize))
      /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)   (*            1.4: ra keeps S + 8 *)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW Q1 Q2. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold ia_MJOIN, mt_pre_mem, mt_wsel, mt_clamp. symex_pc_lit.
    destruct (Z.ltb_spec wnext (off - (out - left))) as [WR|NW]; cbn [fst snd].
    - destruct (Z.ltb_spec (off - (out - left) - wnext) len) as [CL1|CL1].
      + replace (if len <? off - (out - left) - wnext then len else off - (out - left) - wnext)
          with (off - (out - left) - wnext) by (destruct (Z.ltb_spec len (off - (out - left) - wnext)); lia).
        pre_run_open [true; false; false; false; true; false; false; false; true; false; true]
          [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
           RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 47%nat);
           RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 0);
           RVal (EVar 50%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 51%nat);
           RVal (EVar 46%nat)].
        6: symF_cut_acc.
        24-27: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        20-23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        16-19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        12-15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        8-11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        6-7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        5: symF_cut_sok.
        18: (symF_go; (pre_run_post)).
        17: (symF_go; (pre_run_post)).
        16: (symF_go; (pre_run_post)).
        15: (symF_go; (pre_run_post)).
        14: (symF_go; (pre_run_post)).
        13: (symF_go; (pre_run_post)).
        12: (symF_go; (pre_run_post)).
        11: (symF_go; (pre_run_post)).
        10: (symF_go; (pre_run_post)).
        9: (symF_go; (pre_run_post)).
        8: (symF_go; (pre_run_post)).
        7: (symF_go; (pre_run_post)).
        6: (symF_go; (pre_run_post)).
        5: (symF_go; (pre_run_post)).
        4: symF_cut_fb.
        3: symF_cut_vb.
        34-48: (symF_go; (pre_run_post)).
        19-33: (symF_go; (pre_run_post)).
        4-18: (symF_go; (pre_run_post)).
        3: (symF_go; (pre_run_post)).
        2: symF_cut_pins.
        2-8: (symF_go; (pre_run_post)).
        1: symF_cut_sc.
        40-42: (symF_go; (pre_run_post)).
        37-39: (symF_go; (pre_run_post)).
        34-36: (symF_go; (pre_run_post)).
        31-33: (symF_go; (pre_run_post)).
        28-30: (symF_go; (pre_run_post)).
        25-27: (symF_go; (pre_run_post)).
        22-24: (symF_go; (pre_run_post)).
        19-21: (symF_go; (pre_run_post)).
        16-18: (symF_go; (pre_run_post)).
        13-15: (symF_go; (pre_run_post)).
        10-12: (symF_go; (pre_run_post)).
        7-9: (symF_go; (pre_run_post)).
        4-6: (symF_go; (pre_run_post)).
        1-3: (symF_go; (pre_run_post)).
        all: pre_run_post.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPW0" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (13%bv : reg)|]. split; [regm HR (14%bv : reg)|]. split; [regv HR (17%bv : reg)|].
        split; [regv HR (1%bv : reg)|].
        fr_done Hfr.
      + exfalso; lia.
    - destruct (Z.ltb_spec (off - (out - left)) len) as [CL1|CL1].
      + exfalso; lia.
      + exfalso; lia.
  Qed.

  Lemma iamt_pre_win_pB : out - left < off -> off - (out - left) <= whave -> wnext < off - (out - left) -> len <= off - (out - left) - wnext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw (mt_clamp len (fst (mt_wsel (off - (out - left)) wnext wsize)))
      /\ getr R' 14 = zw (WB + snd (mt_wsel (off - (out - left)) wnext wsize))
      /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)   (*            1.4: ra keeps S + 8 *)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW Q1 Q2. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold ia_MJOIN, mt_pre_mem, mt_wsel, mt_clamp. symex_pc_lit.
    destruct (Z.ltb_spec wnext (off - (out - left))) as [WR|NW]; cbn [fst snd].
    - destruct (Z.ltb_spec (off - (out - left) - wnext) len) as [CL1|CL1].
      + exfalso; lia.
      + replace (if len <? off - (out - left) - wnext then len else off - (out - left) - wnext)
          with len by (destruct (Z.ltb_spec len (off - (out - left) - wnext)); lia).
        pre_run_open [true; false; false; false; true; false; false; false; true; false; false]
          [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
           RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 47%nat);
           RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 0);
           RVal (EVar 50%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 51%nat);
           RVal (EVar 46%nat)].
        6: symF_cut_acc.
        24-27: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        20-23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        16-19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        12-15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        8-11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        6-7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        5: symF_cut_sok.
        18: (symF_go; (pre_run_post)).
        17: (symF_go; (pre_run_post)).
        16: (symF_go; (pre_run_post)).
        15: (symF_go; (pre_run_post)).
        14: (symF_go; (pre_run_post)).
        13: (symF_go; (pre_run_post)).
        12: (symF_go; (pre_run_post)).
        11: (symF_go; (pre_run_post)).
        10: (symF_go; (pre_run_post)).
        9: (symF_go; (pre_run_post)).
        8: (symF_go; (pre_run_post)).
        7: (symF_go; (pre_run_post)).
        6: (symF_go; (pre_run_post)).
        5: (symF_go; (pre_run_post)).
        4: symF_cut_fb.
        3: symF_cut_vb.
        35-48: (symF_go; (pre_run_post)).
        21-34: (symF_go; (pre_run_post)).
        7-20: (symF_go; (pre_run_post)).
        3-6: (symF_go; (pre_run_post)).
        2: symF_cut_pins.
        2-8: (symF_go; (pre_run_post)).
        1: symF_cut_sc.
        40-42: (symF_go; (pre_run_post)).
        37-39: (symF_go; (pre_run_post)).
        34-36: (symF_go; (pre_run_post)).
        31-33: (symF_go; (pre_run_post)).
        28-30: (symF_go; (pre_run_post)).
        25-27: (symF_go; (pre_run_post)).
        22-24: (symF_go; (pre_run_post)).
        19-21: (symF_go; (pre_run_post)).
        16-18: (symF_go; (pre_run_post)).
        13-15: (symF_go; (pre_run_post)).
        10-12: (symF_go; (pre_run_post)).
        7-9: (symF_go; (pre_run_post)).
        4-6: (symF_go; (pre_run_post)).
        1-3: (symF_go; (pre_run_post)).
        all: pre_run_post.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPW1" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (13%bv : reg)|]. split; [regm HR (14%bv : reg)|]. split; [regv HR (17%bv : reg)|].
        split; [regv HR (1%bv : reg)|].
        fr_done Hfr.
    - destruct (Z.ltb_spec (off - (out - left)) len) as [CL1|CL1].
      + exfalso; lia.
      + exfalso; lia.
  Qed.

  Lemma iamt_pre_win_pC : out - left < off -> off - (out - left) <= whave -> off - (out - left) <= wnext -> off - (out - left) < len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw (mt_clamp len (fst (mt_wsel (off - (out - left)) wnext wsize)))
      /\ getr R' 14 = zw (WB + snd (mt_wsel (off - (out - left)) wnext wsize))
      /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)   (*            1.4: ra keeps S + 8 *)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW Q1 Q2. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold ia_MJOIN, mt_pre_mem, mt_wsel, mt_clamp. symex_pc_lit.
    destruct (Z.ltb_spec wnext (off - (out - left))) as [WR|NW]; cbn [fst snd].
    - destruct (Z.ltb_spec (off - (out - left) - wnext) len) as [CL1|CL1].
      + exfalso; lia.
      + exfalso; lia.
    - destruct (Z.ltb_spec (off - (out - left)) len) as [CL1|CL1].
      + replace (if len <? off - (out - left) then len else off - (out - left))
          with (off - (out - left)) by (destruct (Z.ltb_spec len (off - (out - left))); lia).
        pre_run_open [true; false; false; false; true; false; true; true; false; true]
          [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
           RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 47%nat);
           RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat);
           RVal (ELit 0); RVal (EVar 51%nat); RVal (EVar 46%nat)].
        6: symF_cut_acc.
        21-24: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        17-20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        13-16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        9-12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        6-8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        5: symF_cut_sok.
        16: (symF_go; (pre_run_post)).
        15: (symF_go; (pre_run_post)).
        14: (symF_go; (pre_run_post)).
        13: (symF_go; (pre_run_post)).
        12: (symF_go; (pre_run_post)).
        11: (symF_go; (pre_run_post)).
        10: (symF_go; (pre_run_post)).
        9: (symF_go; (pre_run_post)).
        8: (symF_go; (pre_run_post)).
        7: (symF_go; (pre_run_post)).
        6: (symF_go; (pre_run_post)).
        5: (symF_go; (pre_run_post)).
        4: symF_cut_fb.
        3: symF_cut_vb.
        35-48: (symF_go; (pre_run_post)).
        21-34: (symF_go; (pre_run_post)).
        7-20: (symF_go; (pre_run_post)).
        3-6: (symF_go; (pre_run_post)).
        2: symF_cut_pins.
        2-8: (symF_go; (pre_run_post)).
        1: symF_cut_sc.
        34-36: (symF_go; (pre_run_post)).
        31-33: (symF_go; (pre_run_post)).
        28-30: (symF_go; (pre_run_post)).
        25-27: (symF_go; (pre_run_post)).
        22-24: (symF_go; (pre_run_post)).
        19-21: (symF_go; (pre_run_post)).
        16-18: (symF_go; (pre_run_post)).
        13-15: (symF_go; (pre_run_post)).
        10-12: (symF_go; (pre_run_post)).
        7-9: (symF_go; (pre_run_post)).
        4-6: (symF_go; (pre_run_post)).
        1-3: (symF_go; (pre_run_post)).
        all: pre_run_post.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPW2" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (13%bv : reg)|]. split; [regm HR (14%bv : reg)|]. split; [regv HR (17%bv : reg)|].
        split; [regv HR (1%bv : reg)|].
        fr_done Hfr.
      + exfalso; lia.
  Qed.

  Lemma iamt_pre_win_pD : out - left < off -> off - (out - left) <= whave -> off - (out - left) <= wnext -> len <= off - (out - left) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw (mt_clamp len (fst (mt_wsel (off - (out - left)) wnext wsize)))
      /\ getr R' 14 = zw (WB + snd (mt_wsel (off - (out - left)) wnext wsize))
      /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)   (*            1.4: ra keeps S + 8 *)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW Q1 Q2. pre_open.
    replace (pca_arm MATCH) with (addr! (AddrA.f_inflate + 0x3810)) by (vm_compute; reflexivity).
    unfold ia_MJOIN, mt_pre_mem, mt_wsel, mt_clamp. symex_pc_lit.
    destruct (Z.ltb_spec wnext (off - (out - left))) as [WR|NW]; cbn [fst snd].
    - destruct (Z.ltb_spec (off - (out - left) - wnext) len) as [CL1|CL1].
      + exfalso; lia.
      + exfalso; lia.
    - destruct (Z.ltb_spec (off - (out - left)) len) as [CL1|CL1].
      + exfalso; lia.
      + replace (if len <? off - (out - left) then len else off - (out - left))
          with len by (destruct (Z.ltb_spec len (off - (out - left))); lia).
        pre_run_open [true; false; false; false; true; false; true; true; false; false]
          [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
           RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 47%nat);
           RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat);
           RVal (ELit 0); RVal (EVar 51%nat); RVal (EVar 46%nat)].
        6: symF_cut_acc.
        21-24: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        17-20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        13-16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        9-12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        6-8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (pre_run_post)).
        5: symF_cut_sok.
        16: (symF_go; (pre_run_post)).
        15: (symF_go; (pre_run_post)).
        14: (symF_go; (pre_run_post)).
        13: (symF_go; (pre_run_post)).
        12: (symF_go; (pre_run_post)).
        11: (symF_go; (pre_run_post)).
        10: (symF_go; (pre_run_post)).
        9: (symF_go; (pre_run_post)).
        8: (symF_go; (pre_run_post)).
        7: (symF_go; (pre_run_post)).
        6: (symF_go; (pre_run_post)).
        5: (symF_go; (pre_run_post)).
        4: symF_cut_fb.
        3: symF_cut_vb.
        35-48: (symF_go; (pre_run_post)).
        21-34: (symF_go; (pre_run_post)).
        7-20: (symF_go; (pre_run_post)).
        3-6: (symF_go; (pre_run_post)).
        2: symF_cut_pins.
        2-8: (symF_go; (pre_run_post)).
        1: symF_cut_sc.
        34-36: (symF_go; (pre_run_post)).
        31-33: (symF_go; (pre_run_post)).
        28-30: (symF_go; (pre_run_post)).
        25-27: (symF_go; (pre_run_post)).
        22-24: (symF_go; (pre_run_post)).
        19-21: (symF_go; (pre_run_post)).
        16-18: (symF_go; (pre_run_post)).
        13-15: (symF_go; (pre_run_post)).
        10-12: (symF_go; (pre_run_post)).
        7-9: (symF_go; (pre_run_post)).
        4-6: (symF_go; (pre_run_post)).
        1-3: (symF_go; (pre_run_post)).
        all: pre_run_post.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMPW3" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (13%bv : reg)|]. split; [regm HR (14%bv : reg)|]. split; [regv HR (17%bv : reg)|].
        split; [regv HR (1%bv : reg)|].
        fr_done Hfr.
  Qed.

  Lemma iamt_pre_win : out - left < off -> off - (out - left) <= whave ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MATCH)) M s6a_rom) (mkst R' (zw ia_MJOIN) mt_pre_mem s6a_rom)
      /\ getr R' 13 = zw (mt_clamp len (fst (mt_wsel (off - (out - left)) wnext wsize)))
      /\ getr R' 14 = zw (WB + snd (mt_wsel (off - (out - left)) wnext wsize))
      /\ getr R' 17 = zw pp /\ getr R' 1 = zw (S + 8)   (*            1.4: ra keeps S + 8 *)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H7 H28 H21 H22 H25 HFA HS HZ Hnx Hoff Hout Hl Hpp Hlen Hwin HWB DSF DZF DZS AmF AmS AmZ ZS ZZ
              C208 C376 C448 C152 C144 C136 C128 C256 C224 C488 C504 COF CWH CWN CWS CSN CWB CL W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros LT BW.
    destruct (Z_lt_le_dec wnext (off - (out - left))) as [P1|P1].
    - destruct (Z_lt_le_dec (off - (out - left) - wnext) len) as [P2|P2].
      + exact (iamt_pre_win_pA LT BW P1 P2).
      + exact (iamt_pre_win_pB LT BW P1 P2).
    - destruct (Z_lt_le_dec (off - (out - left)) len) as [P2|P2].
      + exact (iamt_pre_win_pC LT BW P1 P2).
      + exact (iamt_pre_win_pD LT BW P1 P2).
  Qed.
End Pre.
End FXG.
