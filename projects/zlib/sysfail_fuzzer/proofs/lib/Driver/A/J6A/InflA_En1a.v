(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Lemma cell_write_same_eqA : forall mem a a' (w : nat) v v',
  a' = a -> v' mod 2 ^ (8 * Z.of_nat w) = v mod 2 ^ (8 * Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes mem (zw a') (Z_to_le_bytes w v')) a w v.
Proof.
  intros mem a a' w v v' -> Hv Ha Haw. eapply cell_mod; [apply cell_write_same; lia | symmetry; exact Hv].
Qed.

Lemma word_le_ZA : forall (n : nat) (w : word), word_to_le_bytes n w = Z_to_le_bytes n (bv_unsigned w).
Proof. reflexivity. Qed.

Local Ltac slot :=
  rewrite ?word_le_ZA;
  repeat (first [ apply cell_write_same_eqA; [lia | first [reflexivity | f_equal; lia | rewrite ?Z.mod_mod by lia; lia]
                                              | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia
                                                                           | cbn; lia] ]).

 
Definition en_SM : Z := AddrAS.f___asan_stack_malloc_0.
Definition en_SMRET : Z := (addr! (AddrAS.f_inflate + 0x74)).
Definition en_H : Z := (addr! (AddrAS.f_inflate + 0xa8)).

Section En0.
  Variables (M : word -> option byte) (R : bvmap 5 word) (sp ZP flush : Z).
  Variable RNG : footprint.
  Hypothesis H2 : getr R 2 = zw sp.
  Hypothesis H10 : getr R 10 = zw ZP.
  Hypothesis H11 : getr R 11 = zw flush.
  Hypothesis Hsp : 2 ^ 20 <= sp < 2 ^ 47.
  Hypothesis HZP : 0 <= ZP < 2 ^ 63.
  Hypothesis Hfl : 0 <= flush <= 6.
  Hypothesis HRT : rt_cellsA M.
  Hypothesis WF : forall x : word, sp - 640 <= bv_unsigned x < sp -> M x <> None.
  Hypothesis Rf : rng RNG (sp - 640) 640.
  

  Hypothesis Rimg : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).

  Lemma ia_en0 :
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw pca_inflate) M s6a_rom) (mkst R1 (zw en_SM) M1 s6a_rom)
      

      /\ getr R1 1 = zw en_SMRET /\ getr R1 2 = zw (fa_ofA sp) /\ getr R1 8 = zw sp /\ getr R1 9 = zw (fa_ofA sp)
      /\ getr R1 10 = zw 64 /\ getr R1 18 = zw ZP /\ getr R1 22 = zw flush /\ getr R1 21 = zw SHB
      /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 22; 21]%bv = false -> getr R1 q = getr R q)
      /\ agree_out [(sp - 640, 640)] M M1 /\ (forall x, M x <> None -> M1 x <> None)
      /\ (forall r o, In (r, o) ia_saved -> cell s6a_segs M1 (sp - IA_SAVE + o) 8 (bv_unsigned (getr R (Z_to_bv 5 r)))).
  Proof using H2 H10 H11 Hsp HZP Hfl HRT WF Rf Rimg.
    destruct HRT as ((Hgot & Hvar) & Huar & HUG & _ & _).
    pose proof (CellBridge.rw_cells_C8_cell s6a_segs M _ _ Hgot) as Cgot.
    pose proof (CellBridge.rw_cells_C8_cell s6a_segs M _ _ Hvar) as Cvar.
    pose proof (CellBridge.rw_cells_C8_cell s6a_segs M _ _ HUG) as Cug.
    pose proof (CellBridge.rw_cells_C4_cell s6a_segs M _ _ Huar) as Cflag.
     
    change (rdn s6a_segs M (zw (0 + addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT)) 8
            = Some (Z_to_le_bytes 8 (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR))) in Cgot.
    change (rdn s6a_segs M (zw (0 + addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR)) 8
            = Some (Z_to_le_bytes 8 2147450880)) in Cvar.
    change (rdn s6a_segs M (zw (0 + addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT)) 8
            = Some (Z_to_le_bytes 8 (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.A_UAR))) in Cug.
    change (rdn s6a_segs M (zw (0 + addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.A_UAR)) 4
            = Some (Z_to_le_bytes 4 1)) in Cflag.
    clear Hgot Hvar HUG Huar.
    unfold pca_inflate, en_SM. symex_pc_lit.
    

    symF_open s6a_segs (CFG [] [] [] [AddrAS.f___asan_stack_malloc_0] []) 40%nat [false]
      [RVal (ELit (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.A_UAR));
       RVal (ELit (addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR)); RVal (ELit 1);
       RVal (ELit 2147450880)]
      [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat)]
      [(32%nat, 2^47); (33%nat, 2^63); (34%nat, 7)]
      NoRegions [sp; ZP; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! AddrAS.f_inflate)) M s6a_rom) R1 HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try symex_read_auto.
    all: try side.
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN0" G end.
    exists R1. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN0" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; first [reflexivity | apply bv_eq; vm_compute; reflexivity]|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; unfold fa_ofA, IA_SAVE; first [reflexivity | f_equal; f_equal; lia]|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (9%bv : reg) as A; rewrite A; unfold fa_ofA, IA_SAVE; first [reflexivity | f_equal; f_equal; lia]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
    split; [fr_done Hfr|].
    split.
    { rewrite ?word_le_ZA.
      repeat (apply agree_out_wbytes;
              [| lia
               | rewrite ?length_Z_to_le_bytes; cbn; lia
               | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]).
      apply agree_out_refl. }
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    intros r o Hin. unfold ia_saved in Hin. cbn [In] in Hin. unfold IA_SAVE.
     
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; slot; fail |].
    contradiction.
  Qed.
End En0.

 
Lemma land_m32_al : forall x, x mod 32 = 0 -> Z.land x (-32) = x.
Proof.
  intros x Hx. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 5) with 32. pose proof (Z.div_mod x 32 ltac:(lia)). lia.
Qed.

 
Section EnF.
  Variables (M : word -> option byte) (R : bvmap 5 word) (F : Z).
  Variable RNG : footprint.
  Hypothesis H10 : getr R 10 = zw F.
  Hypothesis HF : 0 < F < 2 ^ 64.

  Lemma ia_en_fake :
    exists R1, mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R1 (zw en_H) M s6a_rom)
      /\ getr R1 25 = zw F /\ (forall q, reg_in q [25]%bv = false -> getr R1 q = getr R q).
  Proof using H10 HF.
    unfold en_SMRET, en_H. symex_pc_lit.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrAS.f_inflate + 0xa8))] []) 10%nat [true] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2^64)] NoRegions [F] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x74))) M s6a_rom) R1 HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-ENF" G end.
    exists R1. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-ENF" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End EnF.

 
Section EnR.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA : Z).
  Variable RNG : footprint.
  Hypothesis H2 : getr R 2 = zw FA.
  Hypothesis H10 : getr R 10 = zw 0.
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis W4 : forall x : word, FA - 4096 <= bv_unsigned x < FA - 4088 -> M x <> None.
  Hypothesis R4 : rng RNG (FA - 4096) 8.

  Lemma ia_en_real :
    exists R1, mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom)
                       (mkst R1 (zw en_H) (wbytes M (zw (FA - 4096)) (Z_to_le_bytes 8 0)) s6a_rom)
      /\ getr R1 25 = zw (FA - 64) /\ getr R1 2 = zw (FA - 64) /\ getr R1 10 = zw 0
      /\ (forall q, reg_in q [2; 11; 25]%bv = false -> getr R1 q = getr R q).
  Proof using H2 H10 HFA HFAa W4 R4.
    assert (Hl : Z.land (FA + -64) (-32) = FA - 64) by (rewrite land_m32_al by (Z.div_mod_to_equations; lia); lia).
    unfold en_SMRET, en_H. symex_pc_lit.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrAS.f_inflate + 0xa8))] []) 20%nat [false; false] (@nil (option expr))
      [(2, EVar 32%nat); (10, ELit 0)] [(32%nat, 2^47)] NoRegions [FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x74))) M s6a_rom) R1 HR Hfr Hms.
    all: rewrite ?Hl.
    all: try side.
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-ENR" G end.
    exists R1. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-ENR" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Hl; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; rewrite ?Hl; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End EnR.
End FXG.
