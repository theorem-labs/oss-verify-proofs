(* E24b, IbDisp6 (       ): the mode dispatch at 0x148 (        ): s2 = 0, a1 = mode - 16191 (the bias at 104(sp)),
   s7 = -2; in range the jump table at lenfix+0x71a (96(sp); word offsets from its base, read-only data) sends each of the
   walk's six modes to its arm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Tab7.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** the jump table: 19 targets (every index but the six modes' goes to inf_leave) *)
Definition IB_JTAB : Z := AddrU.a_inflateBack_1.
Definition ibjt_pcs : list Z :=
  [pcb_arm TYPE; pcb_leave; pcb_arm STORED; pcb_leave; pcb_leave; pcb_arm TABLE; pcb_leave; pcb_leave; pcb_leave;
   pcb_arm LEN; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_arm DONE;
   pcb_arm BAD].
Definition ibjt_off (k : Z) : Z := nth (Z.to_nat k) ibjt_pcs 0 - IB_JTAB.

Lemma ibjt_chk : chk_rom s6u_segs IB_JTAB (ctab_byte ibjt_off) (4 * 19) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ibjt_cells : forall mem, rod6_clear mem -> cells s6u_segs mem IB_JTAB 4 4 19 ibjt_off.
Proof.
  intros mem HM. apply (rom_code_cells s6u_segs IB_JTAB ibjt_off 19 mem ibjt_chk); [| unfold IB_JTAB; lia | unfold IB_JTAB; lia].
  intros x Hx. apply HM. unfold IB_JTAB, ROD6_LO, ROD6_HI in *. lia.
Qed.

Lemma ibjt_read : forall mem (a : Z) k e,
  rod6_clear mem -> 0 <= k < 19 -> a = IB_JTAB + 4 * k -> e = ibjt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, rdn s6u_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (ibjt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Definition ibD_C : cfg :=
  CFG [] [] [] [pcb_arm TYPE; pcb_arm STORED; pcb_arm TABLE; pcb_arm LEN; pcb_arm DONE; pcb_arm BAD] [].

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, rdn s6u_segs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IB_JTAB) / 4) in
      apply (ibjt_read m a k e Hrod); [lia | unfold IB_JTAB; lia | vm_compute; reflexivity | lia]
  | |- exists bs, rdn s6u_segs _ _ 8 = Some bs /\ _ => fail
  | |- @ex _ _ => fail
  | |- _ => first [ lia | sep_solve ]
  end.

(* the bias add (a1 = mode + 2^64 - 16191) is cut off from the table read: symex keeps literals unwrapped, so the index
   is restated mod 2^64 (zw) between the two runs *)
Definition ibD1_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x144))] [].

(** s2 = 0; a1 = mode - 16191 (the bias at 104(sp)) *)
Lemma ib_disp_a : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  getr R 2 = zw FR -> getr R 11 = zw m -> 0 < FR < 2 ^ 63 -> cell s6u_segs M (FR + 104) 8 (- TYPE) ->
  exists R', msteps s6u_segs (mkst R (zw pcb_disp) M s6u_rom)
                    (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom)
    /\ getr R' 11 = zw (m - TYPE) /\ getr R' 18 = zw 0
    /\ (forall q, reg_in q [11; 12; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros m R M FR Hm H2 H11 HFR C104.
  pose proof (cell_neg8 M _ TYPE C104 ltac:(unfold TYPE; lia)) as C104'.
  unfold pcb_disp. symex_pc_lit.
  destruct Hm as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  all: lazymatch type of H11 with
       | getr _ _ = zw ?m =>
           symex s6u_segs ibD1_C 10%nat (@nil bool) [RVal (ELit 18446744073709535425)]
             [(2, EVar 32%nat); (11, ELit m)] [(32%nat, 2 ^ 63)] NoRegions [FR] NoVals F0 F0'
             (mkst R (zw (addr! (AddrU.f_inflateBack + 0x138))) M s6u_rom) R' HR Hfr Hms
       end.
  all: try (eapply ib_cell_read8; [exact C104' | unfold TYPE; lia | unfold TYPE; lia]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(**       G06 r2 (   ): one case of [ib_disp_b] (the 11-15 text ran these steps as [all:] lines over the six cases) *)
Local Ltac ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq :=
  lazymatch type of H11 with
  | getr _ _ = zw ?k =>
      let e := eval vm_compute in (ibjt_off k) in
      (*                    the value is AddrU.a_inflateBack_1, the frame's FR + 96 cell (      G06 r2: by its name) *)
      symex s6u_segs ibD_C 20%nat [true] [RVal (ELit AddrU.a_inflateBack_1); RVal (ELit e)]
        [(2, EVar 32%nat); (11, ELit k)] [(32%nat, 2 ^ 63)] NoRegions [FR] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom) R' HR Hfr Hms
  end;
  try (eapply ib_cell_read8; [exact C96 | unfold IB_JTAB; lia | unfold IB_JTAB; lia]);
  try dside Hrod;
  match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPB" G end;
  exists R'; split;
    [lazymatch goal with |- msteps _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|];
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|];
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(** s7 = -2; in range (a1 <= 18): the table's entry, jr *)
Lemma ib_disp_b : forall (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (k = 0 \/ k = 2 \/ k = 5 \/ k = 9 \/ k = 17 \/ k = 18) ->
  rod6_clear M -> getr R 2 = zw FR -> getr R 11 = zw k -> 0 < FR < 2 ^ 63 -> cell s6u_segs M (FR + 96) 8 IB_JTAB ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x144))) M s6u_rom)
                    (mkst R' (zw (pcb_arm (k + TYPE))) M s6u_rom)
    /\ getr R' 26 = zw (-2) /\ (forall q, reg_in q [11; 12; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros k R M FR Hk Hrod H2 H11 HFR C96.
  (*       G06 r2 (   ): the six cases one sentence each, the same steps as the 11-15 text's [all:] lines *)
  destruct Hk as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
  - ib_dispb_case R M FR H11 C96 Hrod R' HR Hfr Hms A q Hq.
Qed.

(** one of the six modes in a1: its arm, with s2 = 0 and s7 = -2 *)
Lemma ib_disp : forall (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FR : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  rod6_clear M -> getr R 2 = zw FR -> getr R 11 = zw m -> 0 < FR < 2 ^ 63 ->
  cell s6u_segs M (FR + 104) 8 (- TYPE) -> cell s6u_segs M (FR + 96) 8 IB_JTAB ->
  exists R', msteps s6u_segs (mkst R (zw pcb_disp) M s6u_rom) (mkst R' (zw (pcb_arm m)) M s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-2)
    /\ (forall q, reg_in q [11; 12; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros m R M FR Hm Hrod H2 H11 HFR C104 C96.
  assert (Hk : m - TYPE = 0 \/ m - TYPE = 2 \/ m - TYPE = 5 \/ m - TYPE = 9 \/ m - TYPE = 17 \/ m - TYPE = 18)
    by (unfold TYPE, STORED, TABLE, LEN, DONE, BAD in Hm |- *; lia).
  destruct (ib_disp_a m R M FR Hm H2 H11 HFR C104) as (R1 & MS1 & R1_11 & R1_18 & FR1).
  destruct (ib_disp_b (m - TYPE) R1 M FR Hk Hrod ltac:(rewrite (FR1 (2%bv : reg) eq_refl); exact H2) R1_11 HFR C96)
    as (R2 & MS2 & R2_23 & FR2).
  replace (m - TYPE + TYPE) with m in MS2 by lia.
  exists R2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
  split; [rewrite (FR2 (18%bv : reg) eq_refl); exact R1_18|]. split; [exact R2_23|].
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
