(*           (                ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as the r2 imports SendTree6a_1 / LmatchApi6a and BtFrameFk6a) *)
(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan longest_match, from unit-d's parked part A,          ): part B of the walk for
   LmatchApi6a.longest_match_run6aF: what the loop states give (the window and prev cells, the shadow of the state,
   the window and prev, all kept under LINVa's agree_out), the match_start store, and the chain body: from the chain
   loop's head (+0x1dc) to a reject (+0x55c) or to the compare loop's head (+0x270). D6U/Lmatch6u_run.body_step's
   run, on the ASan code: each window byte behind its shadow byte, plus the scan side's two shadow bytes (s5 / s7).
   r1 (unit-d, with part A's S17 fix): the Zify override Local, so it does not reach the files that require this one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Lmatch6aA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* part A's read hook: MemRel's cell / cells reads behind ShadowSym's shadow bytes *)
Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).
Local Abbreviation LINV := (LINVa mem S sp p ds).

Let Hwb := lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := lma_pb _ _ _ _ _ _ _ HA.
Let HS := lma_S _ _ _ _ _ _ _ HA.
Let HW := lma_W _ _ _ _ _ _ _ HA.
Let HPV := lma_PV _ _ _ _ _ _ _ HA.
Let Hdisj_spS := lma_dspS _ _ _ _ _ _ _ HA.
Let Hdisj_spW := lma_dspW _ _ _ _ _ _ _ HA.
Let Hdisj_spP := lma_dspP _ _ _ _ _ _ _ HA.
Let Hdisj_SW := lma_dSW _ _ _ _ _ _ _ HA.
Let Hdisj_SP := lma_dSP _ _ _ _ _ _ _ HA.
Let Hstr := lma_str _ _ _ _ _ _ _ HA.
Let Hwm := lma_wm _ _ _ _ _ _ _ HA.

(** * The footprint facts, as part A states them *)
Lemma HRFb : rng RNG (sp - 144) 144.
Proof. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRSb : rng RNG S 5968.
Proof. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRWb : rng RNG W WL.
Proof. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRPb : rng RNG PV (2 * PL).
Proof. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRIb : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRSdb : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWdb : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPdb : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lma_div_lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev p] => acc_div HRPdb
      | context [p_window p] => acc_div HRWdb
      | _ => acc_div HRSdb
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRFb
      | context [p_prev p] => acc_by HRPb
      | context [p_window p] => acc_by HRWb
      | context [S] => acc_by HRSb
      | _ => acc_by HRIb
      end
  end.

(** * What a loop state gives *)
Lemma LFa_disj_sh : forall P len, amem_rng P len -> 0 < len ->
  disj_franges (LFa S sp) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len HP Hl y Hy Hin. unfold LFa in Hin. cbn [in_franges] in Hin.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS.
  unfold LM_FRAME6a in Hhi.
  destruct Hin as [Hin|[Hin|[]]].
  - assert (AF : amem_rng (sp - 144) 144) by (unfold amem_rng; right; lia).
    exact (shadow_rng_apart (sp - 144) 144 P len AF HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
  - assert (AM : amem_rng (S + 176) 4) by (unfold amem_rng, ds6a_SIZE in *; lia).
    exact (shadow_rng_apart (S + 176) 4 P len AM HP Hl y Hy ltac:(cbn [in_franges]; left; exact Hin)).
Qed.

Lemma LINV_shz : forall m ms sv, LINV m ms sv ->
  shz0 s6a_segs m S ds6a_SIZE /\ shz0 s6a_segs m W WL /\ shz0 s6a_segs m PV (2 * PL).
Proof.
  intros m ms sv (Hag & _).
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_zP _ _ _ _ _ _ _ HA) as ZP.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP.
  split; [|split].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AS | unfold ds6a_SIZE; lia] | exact ZS].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AW | lia] | exact ZW].
  - eapply shz0_agree; [exact Hag | apply LFa_disj_sh; [exact AP | lia] | exact ZP].
Qed.

Lemma LINV_win : forall m ms sv, LINV m ms sv -> cells s6a_segs m W 1 1 WL (wb w).
Proof.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (lma_win _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> cells s6a_segs m PV 2 2 PL (pb pv).
Proof.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6a_segs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (lma_prev _ _ _ _ _ _ _ HA i Hi). }
  refine (cells_agree_out s6a_segs (LFa S sp) mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LFa, LM_FRAME6a in *. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6a_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

(* the match_start store keeps the invariant, with the stored value *)
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof.
  intros m ms sv v (Hag & Hms & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27
                     & Cn & Cw5 & Cse & Hm1 & Hm2 & Hgr).
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof Hdisj_spS as DspS. pose proof HS as HS'. unfold LM_FRAME6a in DspS.
  unfold LINVa, LFa. unfold ds6a_SIZE in *.
  split; [|split].
  - apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [exact Hag|].
    apply sub_franges_later. apply sub_franges_here; cbn; lia.
  - apply cell_write_same; cbn; lia.
  - repeat match goal with |- _ /\ _ => split end;
    try (apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); assumption).
    + apply mapped_wbytes. exact Hm1.
    + apply mapped_wbytes. exact Hm2.
    + intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
Qed.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let wb_eqI : forall i j, arr_get w i = arr_get w j -> wb w i = wb w j := wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> arr_get w i <> arr_get w j -> wb w i <> wb w j
  := wb_neI w Hwb.

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ] ].

(** * The chain body: +0x1dc to a reject (+0x55c) or the compare loop's head (+0x270) *)
(* the window reads: at W + cur (and + 1), at W + cur + best (and - 1), at W + strstart (and + 1) *)
Definition lmBa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x270)); (addr! (AddrA.f_longest_match + 0x55c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37)].

Local Ltac lrunA dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmBa 60%nat dirs
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (EAdd (EVar 36) (ELit 5))]
    [(5, EVar 36); (11, EVar 33); (30, EVar 34); (8, EVar 38); (29, EVar 39); (12, EAdd (EVar 36) (EVar 37));
     (14, EAdd (EAdd (EVar 36) (EVar 37)) (ELit 1)); (17, ELit 2147450880); (21, EVar 40); (23, EVar 41);
     (2, EAdd (EVar 42) (ELit (-144)))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1)]
    NoRegions
    [0; cur; best; 0; W; strstart; se; se1; (W + strstart) / 2 ^ 3 + 2147450880;
     (W + strstart + 1) / 2 ^ 3 + 2147450880; sp] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x1dc)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        exists R'; split; [exact Hms'|];
        split; [ first [ intros; discriminate
                       | intros _; repeat split;
                         let A := fresh "A" in
                         lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A; rewrite A end;
                         lma_zw_solve ] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma body_stepA : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  getr regs 5 = zw W -> getr regs 11 = zw cur -> getr regs 30 = zw best -> getr regs 8 = zw se ->
  getr regs 29 = zw se1 -> getr regs 12 = zw (W + strstart) -> getr regs 14 = zw (W + strstart + 1) ->
  getr regs 17 = zw 2147450880 -> getr regs 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880) -> getr regs 2 = zw (sp - 144) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (arr_get w (cur + best) =? se)
             || negb (arr_get w (cur + best - 1) =? se1)
             || negb (arr_get w cur =? arr_get w strstart)
             || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1)) in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x1dc)) : word) m s6a_rom)
           (mkst R (if rej then ((waddr! (AddrA.f_longest_match + 0x55c)) : word)
                   else ((waddr! (AddrA.f_longest_match + 0x270)) : word)) m s6a_rom)
    /\ (rej = false -> getr R 26 = zw 0 /\ getr R 19 = zw (W + 5 + cur) /\ getr R 10 = zw (W + cur))
    /\ (forall r : reg, reg_in r [9; 10; 15; 16; 19; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv cur best se se1 HI H5 H11 H30 H8 H29 H12 H14 H17 H21 H23 H2 Hcur Hbest Hse Hse1.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cw5 & _).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  clear HI.
  pose proof (wb_get (cur + best) ltac:(lia)) as E1.
  pose proof (wb_get (cur + best + -1) ltac:(lia)) as E2. replace (cur + best + -1) with (cur + best - 1) in E2 at 2 by lia.
  pose proof (wb_get cur ltac:(lia)) as E3. pose proof (wb_get strstart ltac:(lia)) as E4.
  pose proof (wb_get (cur + 1) ltac:(lia)) as E5. pose proof (wb_get (strstart + 1) ltac:(lia)) as E6.
  (* the run's lia goals see only what they use *)
  clear wb_get ZS ZP Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
  cbn zeta.
  destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb];
   [ destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb];
     [ destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb];
       [ destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb];
         [ lrunA [false; false; false; false; false; false; false; false; false; false] cur best se se1
         | lrunA [false; false; false; false; false; false; false; false; false; true] cur best se se1 ]
       | lrunA [false; false; false; false; false; false; true] cur best se se1 ]
     | lrunA [false; false; false; true] cur best se se1 ]
   | lrunA [false; true] cur best se se1 ].
Qed.

(** * One round of the compare loop: +0x270 to +0x270 (8 more bytes equal, room left) or to the length's
    computation (+0x4f8, ra = the scan pointer). Each byte: the scan side's shadow, the match side's shadow, the
    compare: U's three branches per byte, so U's direction lists carry over as they are *)
Definition lmCa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x270)); (addr! (AddrA.f_longest_match + 0x4f8))]
      [AV (EAdd (EAdd (EVar 32) (EVar 33)) (EVar 35)) 0 1 0 (EAdd (EVar 33) (EVar 35));
       AV (EAdd (EAdd (EAdd (EVar 32) (ELit 5)) (EVar 34)) (EVar 35)) 0 1 0
          (EAdd (EAdd (EVar 34) (EVar 35)) (ELit 5))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

Local Ltac crunA dirs k cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmCa 120%nat dirs
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (ELit 0)]
    [(12, EAdd (EVar 32) (EVar 33)); (26, EVar 35); (10, EAdd (EVar 32) (EVar 34));
     (19, EAdd (EAdd (EVar 32) (ELit 5)) (EVar 34)); (17, ELit 2147450880); (24, ELit 250)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
    [W; strstart; cur; k] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x270)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in
        eexists R', _, _, _; split; [reflexivity|]; ltb_tf;
        split; [exact Hms'|];
        split; [first [intros; discriminate | intros _; symex_reg HR (26%bv : reg) as A; rewrite A; lma_zw_solve] |];
        split; [first [intros; discriminate | intros _; symex_reg HR (1%bv : reg) as A; rewrite A; lma_zw_solve] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma cmp_roundA : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 12 = zw (W + strstart) -> getr regs 26 = zw k -> getr regs 10 = zw (W + cur) ->
  getr regs 19 = zw (W + 5 + cur) -> getr regs 17 = zw 2147450880 -> getr regs 24 = zw 250 ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x270)) : word) m s6a_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrA.f_longest_match + 0x270)) : word)
                       else ((waddr! (AddrA.f_longest_match + 0x4f8)) : word)) m s6a_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 26 = zw (k + 8))
    /\ (ok && (sc' <? strend) = false -> getr R 1 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 9; 15; 16; 20; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv k cur HI H12 H26 H10 H19 H17 H24 Hk Hcur.
  pose proof (LINV_win m ms sv HI) as Hcw.
  destruct (LINV_shz m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  clear HI wb_get ZS ZP Hpb HPV HS Hdisj_spS Hdisj_spP Hdisj_SP Hdisj_SW Hwm Hdisj_spW.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { pose proof (wb_neI (strstart + k + 3) (cur + k + 3) ltac:(lia) ltac:(lia) N1) as Nw1.
       crunA [false; false; true] k cur. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { pose proof (wb_neI (strstart + k + 4) (cur + k + 4) ltac:(lia) ltac:(lia) N2) as Nw2.
       crunA [false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { pose proof (wb_neI (strstart + k + 5) (cur + k + 5) ltac:(lia) ltac:(lia) N3) as Nw3.
       crunA [false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { pose proof (wb_neI (strstart + k + 6) (cur + k + 6) ltac:(lia) ltac:(lia) N4) as Nw4.
       crunA [false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { pose proof (wb_neI (strstart + k + 7) (cur + k + 7) ltac:(lia) ltac:(lia) N5) as Nw5.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { pose proof (wb_neI (strstart + k + 8) (cur + k + 8) ltac:(lia) ltac:(lia) N6) as Nw6.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
              false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
           false; false; false; false; false; false; false; false; false; false; true] k cur.
  - crunA [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
           false; false; false; false; false; false; false; false; false; false; false] k cur.
Qed.

End Walk.
End FXG.
