(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Ll4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, arm LENLENS (       ,           ): the CODES call site and its two returns on the set-16 dsl
   ASan image, footprint form. At +0x148c: next := codes (through a3 = &next), lencode := codes (a0 = &lencode),
   lenbits := 7 (a4 = &lenbits), each store's shadow byte checked; s11 := left (t5); inflate_table(CODES, lens, 19,
   &next, &lenbits, work) by `jal` at +0x14ec (ra = +0x14f0). Its return: 0 (built) reloads a0 / t2 / t6, left from
   s11, have := 0 (frame 216), next from frame 496 into s5, ret := 0 (frame 296), mode := CODELENS (frame 488 - 11,
   through t2) and falls into CODELENS's entry +0x1598; nonzero (not built) stores ret (frame 296), the message
   "invalid code lengths set" (.str.9) through frame 224, reloads a0 / t2 / t4 / t3 / t6, left from s11, mode := BAD
   (+0x3b78) and goes to the dispatch +0x46c. The J6BA twin is IbA_Tab13a.
   zlib 1.4 (                 ): from +0x152c: next (a3), lencode (a0 = frame 192 = S + 128), distcode (a1 = frame
   184 = S + 120) := codes (t0), lenbits (a4 = frame 176) := 7, s6 := left (t4); inflate_table(CODES, lens = t2,
   19, a3, a4, work = frame 88) by `jal` at +0x15a8 (ra = +0x15ac). Built: reloads a0 (416), ra (408), t5 (448),
   t6 (464), left from s6, have := 0 (frame 208), ret := 0 (frame 288), mode := CODELENS (frame 472 - 11, through
   ra) and falls into CODELENS's entry +0x165c. t2 is NOT reloaded: the call clobbers it and CODELENS sets it
   (`mv t2,s11`) before reading it. Not built: ret (frame 288), reloads a0 / ra / t5 / t3 (456) / t6 / t2 (480),
   left from s6, next to frame 496, the message .str.9 through frame 224, then +0x3aac (mode := BAD) and the
   dispatch +0x46c. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a.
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

(* the code points: CODES's return, CODELENS's entry *)
Definition icd_R : Z := (addr! (AddrA.f_inflate + 0x15ac)).
Definition icl_A : Z := (addr! (AddrA.f_inflate + 0x165c)).
Definition icdT_C : cfg := CFG [] [] [] [AddrA.f_inflate_table] [].
Definition icdL_C : cfg := CFG [] [] [] [icl_A] [].
Definition icdD_C : cfg := CFG [] [] [] [itab_D] [].

Lemma icd_ret_ok : ret_ok (zw icd_R).
Proof. unfold icd_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

(** the call site: the three stores and the call *)
Section Call.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S lf : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H13 : getr R 13 = zw (S + 160).
  Hypothesis H10 : getr R 10 = zw (S + 128).
  Hypothesis H11 : getr R 11 = zw (S + 120).
  Hypothesis H28 : getr R 5 = zw (S + 1384).
  Hypothesis H7 : getr R 7 = zw (S + 168).
  Hypothesis H30 : getr R 29 = zw lf.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlf : 0 <= lf < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  Hypothesis C80 : cell s6a_segs M (FA + 88) 8 (S + 808).
  Hypothesis WS : forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icd_call :
    exists R', mstepsF s6a_segs RNG (mkst R (zw izf_C) M s6a_rom)
                 (mkst R' (zw AddrA.f_inflate_table)
                       (wbytes (wbytes (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384)))
                                               (zw (S + 128)) (Z_to_le_bytes 8 (S + 1384)))
                                       (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                               (zw (S + 136)) (Z_to_le_bytes 4 7)) s6a_rom)
      /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
      /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw icd_R /\ getr R' 22 = zw lf
      /\ (forall q, reg_in q [1; 10; 11; 12; 14; 15; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 160) ltac:(lia)) as R144;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    rewrite shadow_of_div in R144, R112, R104, R120; unfold SHB in R144, R112, R104, R120.
    unfold izf_C, icd_R.
    symF_open s6a_segs icdT_C 34%nat [true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat);
       (5, EVar 36%nat); (7, EVar 37%nat); (29, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^64);
       (39%nat, 2^48); (40%nat, 2^48)]
      NoRegions [FA; S + 160; S + 128; S + 120; S + 1384; S + 168; lf; S + 808; S + 136] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x152c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    1: symF_cut_sc.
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
    all: try sh_rd. all: try sh_sep.
    all: try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep).
    all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDC" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CDC" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A;
            first [reflexivity | match goal with |- ?G => idtac "G1-CDC" G end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Call.

(** CODES's returns *)
Section Ret.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP lf x f432 : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  (* 1.4: after the call only the callee-saved registers are known: s1 = FA, s5 = SHB, s7 = have's shadow byte,
     s6 = left, s10 = next *)
  Hypothesis H21 : getr R 23 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H27 : getr R 22 = zw lf.
  Hypothesis H26 : getr R 26 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlf : 0 <= lf < 2 ^ 64.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hf : 0 <= f432 < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 f432.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C464 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C216 : cell s6a_segs M (FA + 208) 8 (S + 156).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Hypothesis WS140 : forall y : word, S + 156 <= bv_unsigned y < S + 160 -> M y <> None.
  Hypothesis W296 : forall y : word, FA + 288 <= bv_unsigned y < FA + 296 -> M y <> None.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    rewrite shadow_of_div in R140, R8; unfold SHB in R140, R8.

  (** built: have := 0, ret := 0, mode := CODELENS, into CODELENS's entry *)
  Lemma icd_ok : getr R 10 = zw 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icd_R) M s6a_rom)
                 (mkst R' (zw icl_A)
                       (wbytes (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0))
                                       (zw (FA + 288)) (Z_to_le_bytes 8 0))
                               (zw (S + 8)) (Z_to_le_bytes 4 16198)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw lf
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 31 = zw (S + 108)
      /\ getr R' 26 = zw x /\ getr R' 11 = zw 16198
      /\ (forall q, reg_in q [1; 10; 11; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H10. pre. unfold icd_R, icl_A.
    symF_open s6a_segs icdL_C 40%nat [true; true; true]
      [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 34%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (22, EVar 35%nat); (26, EVar 36%nat);
       (10, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^64);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; (S + 8) / 2 ^ 3 + 2147450880; lf; x; f432; S + 8; S + 108;
                 S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x15ac))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    1: symF_cut_sc.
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
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDOK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CDOK" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-CDOK" G end; fail]|].
    fr_done Hfr.
  Qed.

  (** not built: ret, the message, mode := BAD, to the dispatch *)
  Lemma icd_bad : forall rt, getr R 10 = zw rt -> 0 <= rt < 2 ^ 64 -> rt <> 0 ->
    0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 640 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> shz0 s6a_segs M ZP 112 ->
    cell s6a_segs M (FA + 224) 8 (ZP + 48) -> cell s6a_segs M (FA + 456) 8 (S + 28) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icd_R) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 rt))
                                               (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__9))
                               (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108)
      /\ getr R' 7 = zw (S + 56) /\ getr R' 29 = zw lf /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 7; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof.
    intros rt H10 Hrt Hrt0 HZ HZa DZS DZF AmZ Zz C224 C456 WZ FpZ FpZs. pre. unfold icd_R, itab_D.
    pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ. rewrite shadow_of_div in RZ. unfold SHB in RZ.
    symF_open s6a_segs icdD_C 40%nat [false; true; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 34%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (22, EVar 35%nat); (10, EVar 42%nat);
       (26, EVar 43%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^64)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; (S + 8) / 2 ^ 3 + 2147450880; lf; ZP + 48; f432; S + 8; S + 28;
                 S + 108; S + 56; rt; x]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x15ac))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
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
    1: symF_cut_sc.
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
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CDBAD" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Ret.
End FXG.
