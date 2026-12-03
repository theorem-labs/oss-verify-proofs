                                                                                                                             
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                              
                                                                                                                       
                                                                                                                                  
                                                                                                                
                                                                                                                        
                                                                                                               
                                                                                              
                                                                                                                                
                                                                                                                                                                                                   
                                                                                                        
                                                                                                            
                                                                                                                      
                                                                                                                  
                                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

                                                         
Definition IA_MOD31 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_inflate_5.                                                                                                          
Definition MOD31_MAGICA : Z := 595056260442243601.
Lemma ia_mod31_chk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.chk_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs IA_MOD31 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.tab64_byte (fun _ => MOD31_MAGICA)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ia_mod31_cell : forall mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear mem ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem IA_MOD31 8 MOD31_MAGICA.
Proof.
  intros mem HM.
  pose proof (tab_cell8 s6a_segs mem IA_MOD31 (fun _ => MOD31_MAGICA) 1 0 ia_mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold IA_MOD31; lia).
  intros x Hx. apply HM. unfold IA_MOD31, IbCtx6a.RODA_LO, IbCtx6a.RODA_HI in *. cbn in *. lia.
Qed.

                                                                                                       
Lemma ihd_m31 : forall hold, 0 <= hold < 2 ^ 64 ->
  ((((hold * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + hold / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601
   <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 = 0).
Proof.
  intros hold Hh. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)).
  change (-38083600668303590433) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.INV31X. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.inv31_exec.
  assert (Bx : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold < 2 ^ 64).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx. pose proof (Z.mod_pos_bound hold (2 ^ 8) ltac:(lia)).
    assert (0 <= hold / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia. }
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.mod31_magic _ Bx) as Mg.
  change InflRod6.MOD31_MAGIC with 595056260442243601 in Mg.
  destruct (Z.ltb_spec ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.INV31) mod 2 ^ 64) 595056260442243601);
    destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31) 0); try discriminate Mg; split; intros; try assumption; lia.
Qed.

Local Ltac rom_rd C := exists (Z_to_le_bytes 8 595056260442243601); split; [exact C| vm_compute; reflexivity].

Definition ihd_BH : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x240c)).
Definition ihd_M : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3518)).
Definition ihdBH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_BH] [].
Definition ihdM_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_M] [].

Section Z1.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (wrap hold : Z).
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw wrap.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Mrod : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear Mb.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).

                                             
  Lemma ihd_z1_w : Z.land wrap 1 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_BH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H1. assert (W1 : wrap mod 2 ^ 1 = 0) by (rewrite <- Z.land_ones by lia; exact H1). unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 20%nat [true] (@nil (option expr)) [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1W" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1W" T end; fail]|].
    fr_done Hfr.
  Qed.

  Local Ltac pre :=
    pose proof (ia_mod31_cell Mb Mrod) as Crod; unfold IA_MOD31, MOD31_MAGICA in Crod;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)) as Ex.

                                                                 
  Lemma ihd_z1_ok : Z.land wrap 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_M) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_M.
    symexF s6a_segs ihdM_C 30%nat [false; false] [RVal (ELit 595056260442243601)]
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1OK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1OK" T end; fail]|].
    fr_done Hfr.
  Qed.

                                                                    
  Lemma ihd_z1_bad : Z.land wrap 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_BH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 30%nat [false; true] [RVal (ELit 595056260442243601)]
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1BAD" T end; fail]|].
    fr_done Hfr.
  Qed.
End Z1.
End FXG.
