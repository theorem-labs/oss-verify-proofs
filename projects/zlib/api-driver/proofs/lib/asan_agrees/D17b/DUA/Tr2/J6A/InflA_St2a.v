(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_St2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): the STORED arm, machine level, part 2: the check (+0x1184:
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   (hold >> 16) ^ (hold & 0xffff) = 0xffff) and its three ends, in InflA_Cp1a's form:
   - ist_bad: failed: frame 496 := next, strm->msg := "invalid stored block lengths" (.str.7), mode := BAD (+0x3b78),
     to the dispatch head;
   - ist_okT / ist_okC: passed: length := hold & 0xffff (its shadow checked through frame 504), hold := 0, mode := COPY_
     (its shadow checked), bits := 0; flush = Z_TREES: s3 := 0 (+0x4bd0), s11 := ret (frame 296), &next_out's shadow
     checked (frame 368), to pca_leave; else on into COPY_'s code (InflA_Cp1a.icp_U). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_St1a.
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Definition IA_MSG_SB : Z := AddrA.d_inflate____str__7.   (* .str.7, "invalid stored block lengths";               STATEMENT edit (to           ): the 11-15 literal -> its AddrA name, same string in the r2 ELF (               ) *)
Definition istD_C : cfg := CFG [] [] [] [pca_disp] [].
Definition istL_C : cfg := CFG [] [] [] [pca_leave] [].
Definition istU_C : cfg := CFG [] [] [] [icp_U] [].

Section Chk.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx hold fl rt : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl < 2 ^ 63.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 fl.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Definition st_bad_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 nx)) (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_SB))
           (zw (S + 8)) (Z_to_le_bytes 4 BAD).
  Definition st_ok_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -15)).

  Local Ltac chk_open :=
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504);
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DZF; hide DZS.

  Local Ltac chk_tac :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  (** failed: msg + mode BAD, to the dispatch head *)
  Lemma ist_bad : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_X) M s6a_rom) (mkst R' (zw pca_disp) st_bad_mem s6a_rom)
      /\ getr R' 1 = zw (S + 8)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H7 H22 H25 H28 H21 H26 HFA HS HZ Hnx Hh DSF DZF DZS AmF AmS AmZ ZS ZZ C224 C488 C504 W496 W48 W8
              Rf Rs Rsh Rz Rzsh.
    intros Hc. try clear C232 C296 C368 Hfl Hrt W92. chk_open.
    unfold ist_X, pca_disp, st_bad_mem, IA_MSG_SB. symex_pc_lit.
    symF_open s6a_segs istD_C 40%nat [true; true; false]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (21, ELit 2147450880);
       (26, EVar 35%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^48);
       (38%nat, 2^15)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3; nx; hold; ZP + 48; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1168))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: symF_cut_sok.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: symF_cut_sc.
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    all: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STBAD" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (1%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** passed, flush = Z_TREES: length, hold := 0, mode := COPY_, bits := 0, s11 := ret, to pca_leave *)
  Lemma ist_okT : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> fl = 6 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_X) M s6a_rom) (mkst R' (zw pca_leave) st_ok_mem s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0 /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 12; 13; 19; 20; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H7 H22 H25 H28 H21 H26 HFA HS HZ Hnx Hh Hfl Hrt DSF DZF DZS AmF AmS AmZ ZS ZZ C232 C296 C368 C488
              C504 W8 W92 Rf Rs Rsh Rz Rzsh.
    intros Hc F6. try clear C224 W48 W496. chk_open.
    unfold ist_X, pca_leave, st_ok_mem. symex_pc_lit.
    symF_open s6a_segs istL_C 40%nat [false; true; true; false; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (21, ELit 2147450880);
       (31, EVar 35%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^57);
       (38%nat, 2^15); (39%nat, 2^63); (40%nat, 2^64); (41%nat, 2^60)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3; S + 108; hold; (S + 108) / 2 ^ 3; BAD; fl; rt;
                 (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1168))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: symF_cut_sok.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: symF_cut_sc.
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    all: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOKT" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (19%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** passed, flush <> Z_TREES: length, hold := 0, mode := COPY_, bits := 0, on into COPY_'s code *)
  Lemma ist_okC : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> fl <> 6 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_X) M s6a_rom) (mkst R' (zw icp_U) st_ok_mem s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H7 H22 H25 H28 H21 H26 HFA HS HZ Hnx Hh Hfl DSF DZF DZS AmF AmS AmZ ZS ZZ C232 C488 C504 W8 W92
              Rf Rs Rsh Rz Rzsh.
    intros Hc F6. try clear C224 C296 C368 Hrt W48 W496. chk_open.
    unfold ist_X, icp_U, st_ok_mem. symex_pc_lit.
    symF_open s6a_segs istU_C 40%nat [false; true; true; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (21, ELit 2147450880);
       (31, EVar 35%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^57);
       (38%nat, 2^15); (39%nat, 2^63)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3; S + 108; hold; (S + 108) / 2 ^ 3; BAD; fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1168))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: symF_cut_sok.
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: symF_cut_sc.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (chk_tac); (try exact Hc); (try (rewrite Z.lxor_comm; exact Hc)) end).
    all: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOKC" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (19%bv : reg)|].
    fr_done Hfr.
  Qed.
End Chk.
End FXG.
