(* reloc14 23e33a297953ff4e55ef10800e256cfb *)
(* ZIB_A, A-CTX (g-residue,           ): the ASan twin of              , the dispatch head at +0x37c (          ).
   The head checks state->mode's shadow byte (frame 368), stores left (s6) into the frame at 400, reloads the mode from
   S + 8 (frame 376), adds the bias (frame 352), sets s3 = -2, bounds the index by 18, moves in_desc to s11, reads the
   jump table ([a1115], word offsets from its base, read-only data), sets s9 = (S + 108) >> 3 (frame 416) and s6 = -2,
   and jumps: each of the walk's six modes to its arm. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the jump table: 19 targets (every index but the six modes' goes to inf_leave) *)
Definition IB_JTAB : Z := AddrA.a_inflateBack_4.
Definition ibjt_pcs : list Z :=
  [pcb_arm TYPE; pcb_leave; pcb_arm STORED; pcb_leave; pcb_leave; pcb_arm TABLE; pcb_leave; pcb_leave; pcb_leave;
   pcb_arm LEN; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_leave; pcb_arm DONE;
   pcb_arm BAD].
Definition ibjt_off (k : Z) : Z := nth (Z.to_nat k) ibjt_pcs 0 - IB_JTAB.

Lemma ibjt_chk : chk_rom s6a_segs IB_JTAB (ctab_byte ibjt_off) (4 * 19) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ibjt_cells : forall mem, roda_clear mem -> cells s6a_segs mem IB_JTAB 4 4 19 ibjt_off.
Proof.
  intros mem HM. apply (rom_code_cells s6a_segs IB_JTAB ibjt_off 19 mem ibjt_chk); [| unfold IB_JTAB; lia | unfold IB_JTAB; lia].
  intros x Hx. apply HM. unfold IB_JTAB, RODA_LO, RODA_HI in *. lia.
Qed.

Lemma ibjt_read : forall mem (a : Z) k e,
  roda_clear mem -> 0 <= k < 19 -> a = IB_JTAB + 4 * k -> e = ibjt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, rdn s6a_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (ibjt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Definition ibD_C : cfg :=
  CFG [] [] [] [pcb_arm TYPE; pcb_arm STORED; pcb_arm TABLE; pcb_arm LEN; pcb_arm DONE; pcb_arm BAD] [].

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, rdn s6a_segs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IB_JTAB) / 4) in
      apply (ibjt_read m a k e Hrod); [lia | unfold IB_JTAB; lia | vm_compute; reflexivity | lia]
  end.

Definition pcb_disp_k : Z := (addr! (AddrA.f_inflateBack + 0x388)).
Definition ibD1_C : cfg := CFG [] [] [] [pcb_disp_k] [].

(** the head from pcb_disp (+ 0x378) to the bias add's end (+ 0x388): a0 = mode - 16191. zlib 1.4 (unit-d
              ): the mode's shadow check and the spill of left to FA + 392 come BEFORE pcb_disp at 1.4 (+ 0x364 ..
    + 0x374, walked by each arm on its way back), so this leg only reads: the mode pointer (frame 368), the mode, - TYPE
    (frame 352). The run is cut there, as IbDisp6p cuts it, so that the index is restated mod 2^64 *)
Lemma ib_disp_a : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  getr R 9 = zw FA ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 352) 8 (- TYPE) ->
  rng RNG FA 472 -> rng RNG S 7176 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_disp) M s6a_rom) (mkst R' (zw pcb_disp_k) M s6a_rom)
    /\ getr R' 10 = zw (m - TYPE) /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm H9 HFA HFAa HS C376 Cm C352 Rf Rs.
  pose proof (cell_neg8 M _ TYPE C352 ltac:(unfold TYPE; lia)) as C352'.
  unfold pcb_disp, pcb_disp_k. symex_pc_lit.
  destruct Hm as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  all: lazymatch goal with
       | Cm : cell _ _ _ 4 ?m |- _ =>
           symexF s6a_segs ibD1_C 20%nat (@nil bool)
             [RVal (EVar 34%nat); RVal (ELit m); RVal (ELit (2 ^ 64 - TYPE))]
             [(9, EVar 32%nat)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 63); (34%nat, 2 ^ 62); (35%nat, 2 ^ 62)]
             NoRegions [FA; 0; S + 8; S + 8] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrA.f_inflateBack + 0x378))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** from + 0x388 with the index k in a0 (zlib 1.4, unit-d           ): `li s8,-2`, in range (`bgeu` taken), the
    table's entry, s4 = (S + 108) >> 3 (`ld a1,416(s1); srl s4,a1,3`), `li s3,-2`, jr *)
Lemma ib_disp_b : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  (k = 0 \/ k = 2 \/ k = 5 \/ k = 9 \/ k = 17 \/ k = 18) ->
  roda_clear M -> getr R 9 = zw FA -> getr R 10 = zw k ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 ->
  cell s6a_segs M (FA + 416) 8 (S + 108) -> rng RNG FA 472 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_disp_k) M s6a_rom) (mkst R' (zw (pcb_arm (k + TYPE))) M s6a_rom)
    /\ getr R' 24 = zw (-2) /\ getr R' 20 = zw (Z.shiftr (S + 108) 3) /\ getr R' 19 = zw (-2)
    /\ (forall q, reg_in q [10; 11; 19; 20; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S Hk Hrod H9 H10 HFA HS C416 Rf Rimg.
  unfold pcb_disp_k.
  destruct Hk as [-> | [-> | [-> | [-> | [-> | ->]]]]].
  all: lazymatch type of H10 with
       | getr _ _ = zw ?k =>
           let e := eval vm_compute in (ibjt_off k) in
           symexF s6a_segs ibD_C 20%nat [true] [RVal (ELit e); RVal (EVar 34%nat)]
             [(9, EVar 32%nat); (10, ELit k)]
             [(32%nat, 2 ^ 62); (33%nat, 2 ^ 63); (34%nat, 2 ^ 62)]
             NoRegions [FA; 0; S + 108] NoVals F0 F0' RNG
             (mkst R (zw (addr! (AddrA.f_inflateBack + 0x388))) M s6a_rom) R' HR Hfr Hms
       end.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one of the six modes in memory: its arm, with s8 = s3 = -2 and s4 = (S + 108) >> 3 (zlib 1.4: memory unchanged;
    left is already in the frame at FA + 392, spilled before pcb_disp) *)
Lemma ib_disp : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  (m = TYPE \/ m = STORED \/ m = TABLE \/ m = LEN \/ m = DONE \/ m = BAD) ->
  roda_clear M -> getr R 9 = zw FA ->
  RODA_HI <= FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (S + 8) 4 m ->
  cell s6a_segs M (FA + 352) 8 (- TYPE) -> cell s6a_segs M (FA + 416) 8 (S + 108) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_disp) M s6a_rom) (mkst R' (zw (pcb_arm m)) M s6a_rom)
    /\ getr R' 24 = zw (-2) /\ getr R' 20 = zw (Z.shiftr (S + 108) 3) /\ getr R' 19 = zw (-2)
    /\ (forall q, reg_in q [10; 11; 19; 20; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm Hrod H9 HFA0 HFAa HS C376 Cm C352 C416 Rf Rs Rimg.
  assert (HFA : 0 < FA < 2 ^ 61) by (unfold RODA_HI in HFA0; lia).
  assert (Hk : m - TYPE = 0 \/ m - TYPE = 2 \/ m - TYPE = 5 \/ m - TYPE = 9 \/ m - TYPE = 17 \/ m - TYPE = 18)
    by (unfold TYPE, STORED, TABLE, LEN, DONE, BAD in Hm |- *; lia).
  destruct (ib_disp_a RNG m R M FA S Hm H9 HFA HFAa HS C376 Cm C352 Rf Rs) as (R1 & MS1 & R1_10 & FR1).
  destruct (ib_disp_b RNG (m - TYPE) R1 M FA S Hk Hrod ltac:(rewrite (FR1 (9%bv : reg) eq_refl); exact H9) R1_10
              HFA HS C416 Rf Rimg)
    as (R2 & MS2 & R2_24 & R2_20 & R2_19 & FR2).
  replace (m - TYPE + TYPE) with m in MS2 by lia.
  exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
  do 3 (split; [assumption|]).
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
