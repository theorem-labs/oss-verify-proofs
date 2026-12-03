(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_WD : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def.                                
Definition A_WD_RET_HGET : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x54)).      
Definition A_WD_CREATE : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x84)).        
Definition A_WD_RET : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x1dc)).          

 
Definition wd_frameA (j0 : list byte) (nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 nw; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].

Definition A_WD_RET_NEW : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x8c)).       
Definition A_WD_NONE : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x1d8)).         
Definition A_WD_RET_U1 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x9c)).        
Definition A_WD_RET_U2 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0xd8)).        
Definition A_WD_RET_U3 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0xe4)).        
Definition A_WD_RET_U4 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x138)).       
Definition A_WD_RET_U5 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x160)).       

 
Definition wbA (bs w : Z) : Z :=
  let base := if ((8 + bs =? 8) && negb (w =? 0))%bool then 9 else 8 + bs in
  if w =? 0 then base else if w =? 1 then - base else base + 16.

Definition A_WD_INIT : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x184)).         
Definition A_WD_RET_DI : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x1ac)).       
Definition A_WD_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x1d4)).     
Definition A_WD_RET_HPUT : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_want_def + 0x228)).     

 
Lemma wbA_nz : forall bs w, 0 < bs < 8 ->
  wbA bs w = if w =? 0 then 8 + bs else if w =? 1 then - (8 + bs) else 8 + bs + 16.
Proof.
  intros bs w H. unfold wbA. replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

 
Fixpoint wdA_checkN (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | S k' => f (Z.of_nat k') && wdA_checkN k' f end.
Lemma wdA_checkN_sound : forall k f, wdA_checkN k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [wdA_checkN] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply IH; [exact H2| lia].
Qed.

 
Lemma wdA_byte_wz : forall (g h : Z -> Z),
  wdA_checkN 256 (fun x => (g x) mod 2 ^ 64 =? (h x) mod 2 ^ 64) = true ->
  forall b, 0 <= b < 256 -> Z_to_bv 64 (g b) = Z_to_bv 64 (h b).
Proof.
  intros g h H b Hb. apply Z_to_bv_eqm. apply Z.eqb_eq.
  apply (wdA_checkN_sound 256 (fun x => (g x) mod 2 ^ 64 =? (h x) mod 2 ^ 64) H b). change (Z.of_nat 256) with 256. exact Hb.
Qed.

Lemma wdA_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma wdA_land255 : forall b, 0 <= b < 256 -> Z.land b 255 = b.
Proof. intros b Hb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 8) with 256. lia. Qed.
