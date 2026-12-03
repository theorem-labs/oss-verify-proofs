(* ZIB_P, P-CTX (g-residue): the P twin of             (       ), the mode dispatch at +0x134 (          ): s0 = 0,
   a0 = mode - 16191 (the bias at 112(sp)), s9 = -2, a1 = 18; in range (`bltu a1,a0` not taken) the jump table at
   lenfix+0x71a (104(sp); word offsets from its base, read-only data) sends each of the walk's six modes to its arm.  The
   run is cut after the bias add (+0x140), as IbDisp6 cuts it, so that the index is restated mod 2^64. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the jump table: 19 targets (every index but the six modes' goes to inf_leave) *)
Definition IB_JTAB : Z := AddrP.a_inflateBack_1.
Definition ibjt_pcs : list Z :=
  [pcb_arm TYPE; pcb_leave; pcb_arm STORED; pcb_leave; pcb_leave; pcb_arm TABLE; pcb_leave; pcb_leave; pcb_leave;
   pcb_arm LEN; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_arm DONE;
   pcb_arm BAD].
Definition ibjt_off (k : Z) : Z := nth (Z.to_nat k) ibjt_pcs 0 - IB_JTAB.

Lemma ibjt_chk : chk_rom DPImg.psegs IB_JTAB (ctab_byte ibjt_off) (4 * 19) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ibjt_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem IB_JTAB 4 4 19 ibjt_off.
Proof.
  intros mem HM. apply (rom_code_cells DPImg.psegs IB_JTAB ibjt_off 19 mem ibjt_chk); [| unfold IB_JTAB; lia | unfold IB_JTAB; lia].
  intros x Hx. apply HM. unfold IB_JTAB, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

Lemma ibjt_read : forall mem (a : Z) k e,
  rod6p_clear mem -> 0 <= k < 19 -> a = IB_JTAB + 4 * k -> e = ibjt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, rdn DPImg.psegs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (ibjt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Definition ibD_C : cfg :=
  CFG [] [] [] [pcb_arm TYPE; pcb_arm STORED; pcb_arm TABLE; pcb_arm LEN; pcb_arm DONE; pcb_arm BAD] [].

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, rdn DPImg.psegs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IB_JTAB) / 4) in
      apply (ibjt_read m a k e Hrod); [lia | unfold IB_JTAB; lia | vm_compute; reflexivity | lia]
  | |- exists bs, rdn DPImg.psegs _ _ 8 = Some bs /\ _ => fail
  | |- @ex _ _ => fail
  | |- _ => first [ lia | sep_solve ]
  end.

Definition ibD1_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x130))] [].

(** s0 = 0; a0 = mode - 16191 (the bias at 112(sp)) *)
Lemma ib_disp_a : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  getr R 2 = zw FR -> getr R 10 = zw m -> 0 < FR < 2 ^ 63 -> cell DPImg.psegs M (FR + 112) 8 (- TYPE) ->
  exists R', msteps DPImg.psegs (mkst R (zw pcb_disp) M s6p_rom)
                    (mkst R' (zw (addr! (AddrP.f_inflateBack + 0x130))) M s6p_rom)
    /\ getr R' 10 = zw (m - TYPE) /\ getr R' 8 = zw 0
    /\ (forall q, reg_in q [8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros m R M FR Hm H2 H10 HFR C112.
  pose proof (cell_neg8 M _ TYPE C112 ltac:(unfold TYPE; lia)) as C112'.
  unfold pcb_disp. symex_pc_lit.
  destruct Hm as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  all: lazymatch type of H10 with
       | getr _ _ = zw ?m =>
           symex DPImg.psegs ibD1_C 10%nat (@nil bool) [RVal (ELit 18446744073709535425)]
             [(2, EVar 32%nat); (10, ELit m)] [(32%nat, 2 ^ 63)] NoRegions [FR] NoVals F0 F0'
             (mkst R (zw (addr! (AddrP.f_inflateBack + 0x124))) M s6p_rom) R' HR Hfr Hms
       end.
  all: try (eapply ib_cell_read8; [exact C112' | unfold TYPE; lia | unfold TYPE; lia]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** s9 = -2, a1 = 18; in range (a0 <= 18): the table's entry, jr *)
Lemma ib_disp_b : forall (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (k = 0 \/ k = 2 \/ k = 5 \/ k = 9 \/ k = 17 \/ k = 18) ->
  rod6p_clear M -> getr R 2 = zw FR -> getr R 10 = zw k -> 0 < FR < 2 ^ 63 -> cell DPImg.psegs M (FR + 104) 8 IB_JTAB ->
  exists R', msteps DPImg.psegs (mkst R (zw (addr! (AddrP.f_inflateBack + 0x130))) M s6p_rom)
                    (mkst R' (zw (pcb_arm (k + TYPE))) M s6p_rom)
    /\ getr R' 25 = zw (-2) /\ (forall q, reg_in q [10; 11; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros k R M FR Hk Hrod H2 H10 HFR C104.
  destruct Hk as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  all: lazymatch type of H10 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (ibjt_off k) in
           (* zlib 1.4: the jump table is at         (AddrP.a_inflateBack_1; 1.3.1: lenfix+0x71a =      ) *)
           symex DPImg.psegs ibD_C 20%nat [false] [RVal (ELit AddrP.a_inflateBack_1); RVal (ELit e)]
             [(2, EVar 32%nat); (10, ELit k)] [(32%nat, 2 ^ 63)] NoRegions [FR] NoVals F0 F0'
             (mkst R (zw (addr! (AddrP.f_inflateBack + 0x130))) M s6p_rom) R' HR Hfr Hms
       end.
  all: try (eapply ib_cell_read8; [exact C104 | unfold IB_JTAB; lia | unfold IB_JTAB; lia]).
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- msteps _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one of the six modes in a0: its arm, with s0 = 0 and s9 = -2 *)
Lemma ib_disp : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  rod6p_clear M -> getr R 2 = zw FR -> getr R 10 = zw m -> 0 < FR < 2 ^ 63 ->
  cell DPImg.psegs M (FR + 112) 8 (- TYPE) -> cell DPImg.psegs M (FR + 104) 8 IB_JTAB ->
  exists R', msteps DPImg.psegs (mkst R (zw pcb_disp) M s6p_rom) (mkst R' (zw (pcb_arm m)) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-2)
    /\ (forall q, reg_in q [8; 10; 11; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros m R M FR Hm Hrod H2 H10 HFR C112 C104.
  assert (Hk : m - TYPE = 0 \/ m - TYPE = 2 \/ m - TYPE = 5 \/ m - TYPE = 9 \/ m - TYPE = 17 \/ m - TYPE = 18)
    by (unfold TYPE, STORED, TABLE, LEN, DONE, BAD in Hm |- *; lia).
  destruct (ib_disp_a m R M FR Hm H2 H10 HFR C112) as (R1 & MS1 & R1_10 & R1_8 & FR1).
  destruct (ib_disp_b (m - TYPE) R1 M FR Hk Hrod ltac:(rewrite (FR1 (2%bv : reg) eq_refl); exact H2) R1_10 HFR C104)
    as (R2 & MS2 & R2_25 & FR2).
  replace (m - TYPE + TYPE) with m in MS2 by lia.
  exists R2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
  split; [rewrite (FR2 (8%bv : reg) eq_refl); exact R1_8|]. split; [exact R2_25|].
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
