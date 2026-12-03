(*                         (                    ; for the AU site proof                              ): the AU twin
                                  ,                     placed ASan r2 text (md5         ) by            's                    
   (paths and AddrA -> AddrAU only, 0 REVIEW lines); over my AU relabels D6A/AsanCalleeIR6a and Sp/A_allocinjF. Statements
   unchanged; one proof line changed: the AU A_hclearA.rt_cellsA_munch takes the runtime range as one interval
   [seg2_lo, kHighMemEnd + 24) where the ASan kit has A_rt_pages, so that unfold is dropped. Original header: *)
(*                        (claim              ; for row A_S01_T: A_fr_T imports it): THE r2 ASan
                                 , the r2 twin of                                    (11-15 names kept), from              's
   relabelled base (             ; 11         -> d_tramp_X renames) with the module paths moved to the r2 ASan tree and the
   relabel's two false LIT (`d_read_stage + 0xdaf0`, the 11-15 image footprint's length) restated by meaning as the
   image footprint rng RNG img_lo (img_hi - img_lo). The r2 tramp_alloc_extend is the 11-15                  instruction
   for instruction (             's check; its auipc targets d_tramp_ext / d_tramp_ext_len by value). *)
(* reloc14 db5bb49005ac01a28e323d8a38285641 *)
(*            ((e) the ASan spine, r1,           ):                 's general call (config_len > 2) on the dsl ASan
   image in the footprint form: memcpy(       , config + 2, min(n, 4096)) through ASan's interceptor, over mmap-port's
                                        (the destination as rw_cells). The twin of                                 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA Callee6a CalleeIF6a CalleeF6a CalleeR6a AsanCalleeIR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA A_allocinjF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA A_hclearA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** a stack fact above the image survives a call that only grows the memory *)
Lemma stk_grow : forall m m' lo hi,
  stk psegs m lo hi -> AddrAU.img_hi <= lo -> (forall x, m x <> None -> m' x <> None) -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI G. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (_ & b & Hb).
  rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
  assert (NN : m' (wa a) <> None) by (apply G; rewrite Hb; discriminate).
  split.
  - rewrite ref_wview_overlay by (rewrite wa_unsigned by lia; lia). exact NN.
  - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia). destruct (m' (wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.

(** asan_win's shadow words are writability facts (A_uwbodyF's lemma) *)
Lemma asan_win_wmonoX : forall (m m' : word -> option byte) P n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold shw in *. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(**      (           ): the extension chunk's split and re-join with a symbolic size N, so that neither cbn nor lia meets
    the unary nat 4096 (each such recast cost about 2 s u) *)
Lemma aefx_cb_split : forall m A (N a : nat) bs, rw_cells psegs m A [CB N bs] -> (a <= N)%nat ->
  rw_cells psegs m A [CB a (firstn a bs); CB (N - a) (skipn a bs)].
Proof.
  intros m A N a bs H Ha. pose proof (proj1 (proj1 H)) as W. cbn [cells_wf cell_wf] in W. destruct W as [W _].
  apply (InitMem.rw_cells_recast psegs _ _ _ _ H).
  - cbn [cells_wf cell_wf]. rewrite firstn_length_le, length_skipn by lia. split; [reflexivity|]. split; [lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
  - cbn [cells_size csize]. lia.
Qed.

Lemma aefx_cb_join : forall m A (N a : nat) bs bs', rw_cells psegs m A [CB a bs; CB (N - a) bs'] -> (a <= N)%nat ->
  rw_cells psegs m A [CB N (bs ++ bs')].
Proof.
  intros m A N a bs bs' H Ha. pose proof (proj1 (proj1 H)) as W. cbn [cells_wf cell_wf] in W. destruct W as (W1 & W2 & _).
  apply (InitMem.rw_cells_recast psegs _ _ _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma aefx_tonat_le4096 : forall n, n <= 4096 -> (Z.to_nat n <= 4096)%nat.
Proof. intros n Hn. apply (proj2 (Nat2Z.inj_le _ _)). change (Z.of_nat 4096) with 4096. lia. Qed.

(** memcpy through the interceptor, its post at the return state, munch-shaped, with sp as the integer SP *)
Definition imemcpyA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word)
    (fc : bv 32) (mem : word -> option byte) (lo SP dst : Z) (n : nat) (bs : list byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegs)
    /\ munch [(dst, dst + Z.of_nat n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegs mem mem' /\ mem_inv psegs mem'
    /\ rw_cells psegs mem' dst [CB n bs]
    /\ stk_shz0 psegs mem' SP 4096 /\ stk psegs mem' lo SP.

Section AefExt.
  Context {rc : runConstT}.

  Lemma imemcpyA_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (lo SP dst src : Z) (n : nat) (bs junk : list byte),
    sp = Z_to_bv 64 SP -> stk psegs mem lo SP -> AddrAU.img_hi <= lo -> bytes_at psegs mem src bs -> length bs = n ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 -> 0 < Z.of_nat n ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    rw_cells psegs mem dst [CB n junk] ->
    shz psegs mem src (Z.of_nat n) -> shz psegs mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win mem src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots mem -> mem_inv psegs mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegs mem SP 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + Z.of_nat n <= SP - 4096 \/ SP <= dst) -> (src + Z.of_nat n <= SP - 4096 \/ SP <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG dst (Z.of_nat n) ->
    evtF psegs RNG (imemcpyA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem lo SP dst n bs)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None mem (seg_rom psegs)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      lo SP dst src n bs junk ESP STK LOI SRC LEN D0 DN S0 SN NP SEP DST SZS SZD AWS AWD RT RTI MI HL S47 SZK MAPS SEPD SEPS
      A0 A1 A2 RIMG RSTK RS RD WS WD.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    assert (RD0 : rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (wa src) n = Some bs).
    { change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      pose proof (Mem.bytes_at_rdn psegs mem src bs 0 n SRC ltac:(lia)) as X.
      replace (src + Z.of_nat 0) with src in X by lia. cbn [skipn] in X. subst n. rewrite firstn_all in X. exact X. }
    eapply evtF_mono.
    - change psegs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeIR6a.imemcpy_run6aR_ok RNG ra sp gp tp t0 t1 t2 s0 s1
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst src n bs junk RD0);
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; rewrite ?US; try eassumption; try lia.
      all: intros _; first [exact (conj WS WD) | exact (conj SZS (conj SZD (conj AWS AWD)))].
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (A_zallocA.agree_out_munch _ _ _ AG) as MU3. cbn [A_zallocA.fr_ivs stk_out] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. rewrite <- LEN. exact MU3. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [rewrite <- LEN; exact RW|]. split; [exact SZ|].
      exact (stk_grow _ _ _ _ STK LOI GR).
  Qed.

  (* memcpy(       , P, k) at the trampoline, k bytes of         as EXA: the facts the frame stores could not carry, by
     the frame's sub-munch MUf (which then goes: call reads one munch), the call, and memcpy's window shadow as u8ro
     so the epilogue's store carries it *)
  (*      (           ): the call in four sentences,            (facts at the call state; it names them SRC1 SZP1 SZX1 RT1
     SZK1 EXAc STc),            (evtF_cut + the spec), all:             (the spec's premises),             (post_call) *)
  Local Ltac aef_mc_pre sp P src k EXA SRC SZP SZX RT WM MUf ST SZK SHA3 :=
    let SHE := fresh "SHE" in let SRC1 := fresh "SRC1" in let SZP1 := fresh "SZP1" in let SZX1 := fresh "SZX1" in
    let RT1 := fresh "RT1" in let SZK1 := fresh "SZK1" in
    assert (SHE : shadow_of (bv_unsigned sp + -16 - 4096) = shadow_of (bv_unsigned sp - (16 + 4096))) by (f_equal; lia);
    let EXAc := fresh "EXAc" in let STc := fresh "STc" in
    pose proof EXA as EXAc; lazymatch type of EXAc with ?T => change (id T) in EXAc end;
    pose proof ST as STc; lazymatch type of STc with ?T => change (id T) in STc end;
    (*      (           ): the call's transport could only drop these two (memcpy writes EXA's window and its stack window
       lies inside ST), each after a failing disjointness lia: cleared here, their id-copies serve the side goals *)
    clear EXA ST;
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SRC1 : bytes_at psegs mk P src)
        by (first [eassumption | eapply (bytes_at_munch psegs); [exact SRC| exact MUf| intros i Hi; cbn [outside]; lia]]);
      assert (SZP1 : shz psegs mk P k)
        by (eapply (A_u32.shz_munch psegs); [lia| lia| lia| | exact SZP| exact MUf];
            intros x Hx; cbn [outside]; unfold HIGHMEM_LO in *; lia);
      assert (SZX1 : shz psegs mk AddrAU.d_tramp_ext k)
        by (eapply (A_u32.shz_munch psegs); [lia| lia| lia| | exact SZX| exact MUf];
            intros x Hx; cbn [outside]; unfold HIGHMEM_LO in *; lia);
      assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MUf| exact WM|
              (* AU: rt_cellsA_munch's runtime range is one interval [seg2_lo, kHighMemEnd + 24) (ASan r2: A_rt_pages) *)
              intros x Hx; cbn [outside]; unfold HIGHMEM_LO in *; lia]);
      assert (SZK1 : stk_shz0 psegs mk (bv_unsigned sp + -16) 4096)
        by (unfold stk_shz0; eapply (bytes_at_munch psegs); [exact SZK| exact MUf|];
            intros i Hi; rewrite repeat_length, SHA3 in Hi; cbn [outside]; lia)
    end;
    clear MUf.

  Local Ltac aef_mc_cut RNG F fc sp lo P src k :=
    eapply ExecF.evtF_cut;
      [ eapply (imemcpyA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ lo (bv_unsigned sp + -16)
                  AddrAU.d_tramp_ext P (Z.to_nat k) src _)
      | ].

  Local Ltac aef_mc_side WM LEN STc SRC1 EXAc SZP1 SZX1 RT1 SZK1 :=
    lazymatch goal with
    | |- forall _, _ => idtac
    | |- rng _ _ _ => solve_rng
    | |- _ => rewrite ?Z2Nat.id by lia;
      lazymatch goal with
      | |- _ = _ => first [reflexivity | f_equal; lia | exact LEN]
      | |- stk _ _ _ _ => unfold id in STc; exact STc
      | |- bytes_at _ _ _ _ => exact SRC1
      | |- rw_cells _ _ _ [CB _ _] => unfold id in EXAc; exact EXAc
      | |- shz _ _ _ _ => first [exact SZP1 | exact SZX1]
      | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win _ _ _ =>
          eapply asan_win_wmonoX; [eassumption| exact WM]
      | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT1
      | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots _ =>
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots;
          change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs; split; [| split]; eassumption
      | |- mem_inv _ _ => eassumption
      | |- stk_shz0 _ _ _ _ => exact SZK1
      | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ =>
          eapply A_zallocA.stk_mapped; [unfold id in STc; exact STc| unfold HIGHMEM_LO in *; lia| lia| lia]
      | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng _ _ _ => eassumption
      | |- _ => lia
      end
    end.

  Local Ltac aef_mc_post sp SRC1 SHA3 SZM :=
    lazymatch type of SRC1 with bytes_at _ ?mk _ _ => StepF.post_call psegs mk end;
    lazymatch goal with H : stk_shz0 _ _ (bv_unsigned sp + -16) 4096 |- _ => rename H into SZM end;
    unfold stk_shz0, shz0 in SZM; rewrite SHA3 in SZM.

  (*      (           ): the Qed split.                 / _ge are                   with the branch premise added;
     each proves the common prefix and one branch, so each Qed holds about half the walk *)
  Lemma A_aef_extend_lt : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
    n < 4096 ->
    let n' := Z.min n 4096 in
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - AEF_EXT_STK -> HIGHMEM_LO <= lo -> bv_unsigned sp <= 2^47 ->
    bv_unsigned sp mod 16 = 0 ->
    rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
    bytes_at psegs m P src -> length src = Z.to_nat n' -> AddrAU.img_hi <= P -> P + n' <= lo ->
    (P + n' <= shadow_of (bv_unsigned sp - AEF_EXT_STK) \/ shadow_of (bv_unsigned sp) + 1 <= P) ->
    mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots m ->
    stk_shz0 psegs m (bv_unsigned sp) AEF_EXT_STK ->
    shz psegs m P n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n' ->
    shz psegs m PAEF_EXT n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m PAEF_EXT n' ->
    a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> 1 <= n -> P + n < 2^64 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG PAEF_EXT n' ->
    evtF psegs RNG (A_aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
  Proof.
    intros until n. intros C. cbv zeta. intros ST LO LOH SP47 SP16 EL EXT SRC LEN PIMG PLO PSH MI RT RTI SZS SZP AWP SZX AWX -> -> N1 PN
      RIMG RSTK RP WSP WSX.
    unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK in *.
    match type of EL with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_ext_len%Z in EL by reflexivity end.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    (*       LX over Z, so that no lia of this proof meets the unary nat 4096 *)
    assert (LX : Z.of_nat (length ext) = 4096)
      by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn [cells_wf cell_wf] in W; destruct W as [W _]; rewrite W; reflexivity).
    (* the shadow arithmetic of the two stack windows *)
    assert (SHA : shadow_of (bv_unsigned sp - (16 + 4096)) + 512 = shadow_of (bv_unsigned sp - 16)
                  /\ shadow_of (bv_unsigned sp - 16) + 2 = shadow_of (bv_unsigned sp) /\ nshz (bv_unsigned sp - 16 - 4096) 4096 = 512%nat
                  /\ 2147450880 <= shadow_of (bv_unsigned sp - (16 + 4096)) /\ shadow_of (bv_unsigned sp) + 1 <= bv_unsigned sp - (16 + 4096)).
    { clear - LO LOH SP47 SP16 RSP. (*       PSH's disjunction doubled every lia below *)
      unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold HIGHMEM_LO in LOH. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [apply Nat2Z.inj; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia|].
      split; Z.div_mod_to_equations; lia. }
    destruct SHA as (SHA1 & SHA2 & SHA3 & SHA4 & SHA5).
    (* memcpy's stack window, its zero shadow and the frame's two shadow bytes *)
    unfold stk_shz0 in SZS.
    pose proof (shz0_sub psegs m (bv_unsigned sp - (16 + 4096)) (16 + 4096) (bv_unsigned sp - 16 - 4096) 4096
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as SZK.
    pose proof (shz0_sub psegs m (bv_unsigned sp - (16 + 4096)) (16 + 4096) (bv_unsigned sp - 16) 16
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as SZF.
    clear SZS.
    assert (NSZ : nshz (bv_unsigned sp - 16) 16 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Nat2Z.inj.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    unfold shz0 in SZF. rewrite NSZ in SZF. cbn [repeat] in SZF.
    destruct RTI as (RTI1 & RTI2 & RTI3).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in RTI1, RTI2, RTI3.
    pose proof (munch_refl [(bv_unsigned sp - (16 + 4096), bv_unsigned sp); (shadow_of (bv_unsigned sp - (16 + 4096)), shadow_of (bv_unsigned sp));
                            (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the frame's own window, for the facts the stores cannot carry *)
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MUf.
    (* mv a2,a0 ; lui a3,1 ; seqz a0,a0 ; bltu a1,a3 *)
    zstep. zstep. zstep. zstep.
    replace (P <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    destruct (Z.ltb_spec n 4096) as [N4|N4]; [| exfalso; clear - N4 C; lia].
    - (* n < 4096: n' = n; split the destination chunk: the first n bytes are memcpy's, the rest stays *)
      brF_t B4. clear B4.
      replace (Z.min n 4096) with n in * by lia.
      apply (aefx_cb_split _ _ _ (Z.to_nat n)) in EXT; [| apply aefx_tonat_le4096; exact (Z.lt_le_incl _ _ N4)].
      apply (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] [_])) in EXT. destruct EXT as [EXA EXB]. cbn [cells_size csize Nat.add] in EXB.
      replace (AddrAU.d_tramp_ext + Z.of_nat (Z.to_nat n + 0)) with (AddrAU.d_tramp_ext + n) in EXB by lia.
      (* addi sp,-16 ; sd ra,8 ; sd s0,0 ; addi a0,-1 ; and s0,a0,a1 ; beqz s0 (not taken) *)
      carve_frame 16%nat ST. zstep. zstep. zstep. zstep. zstep.
      match goal with |- context [Z_to_bv 64 (Z.land ?x n)] =>
        replace (Z.land x n) with n by (change x with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia;
                                         rewrite Z.mod_small by lia; reflexivity) end.
      zstep. brF_f B0. clear B0.
      (* auipc a0 ; addi a0 (       ) ; mv a1,a2 ; mv a2,s0 ; jal memcpy *)
      zstep. zstep. zstep. zstep. zstep.
      aef_mc_pre sp P src n EXA SRC SZP SZX RT WM MUf ST SZK SHA3.
      aef_mc_cut RNG F fc sp lo P src n.
      all: aef_mc_side WM LEN STc SRC1 EXAc SZP1 SZX1 RT1 SZK1.
      aef_mc_post sp SRC1 SHA3 SZM.
      zstep. zstep.
      zstep. zstep. zstep. release_frame FR POST (bv_unsigned sp). zstep.
      (* re-join the extension chunk *)
      replace (AddrAU.d_tramp_ext + n) with (AddrAU.d_tramp_ext + Z.of_nat (cells_size [CB (Z.to_nat n) src])) in EXB by (cbn; lia).
      pose proof (proj2 (Startup_kit.rw_cells_app psegs _ _ [_] [_]) (conj PC EXB)) as EXT'. cbn [app] in EXT'.
      apply (aefx_cb_join _ _ _ (Z.to_nat n)) in EXT'; [| apply aefx_tonat_le4096; exact (Z.lt_le_incl _ _ N4)].
      (* the window's zero shadow: memcpy's 4096 below the frame, then the frame's own two bytes *)
      assert (SZT : stk_shz0 psegs m0 (bv_unsigned sp) (16 + 4096)).
      { unfold stk_shz0 in *. replace (bv_unsigned sp - (16 + 4096)) with (bv_unsigned sp + -16 - 4096) by lia.
        replace (16 + 4096) with (4096 + 16) by lia.
        apply shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia
                        | unfold shz0; rewrite SHA3; exact SZM|].
        replace (bv_unsigned sp + -16 - 4096 + 4096) with (bv_unsigned sp + -16) by lia.
        unfold shz0. rewrite NSZ. exact SZF. }
      apply evtF_done. unfold A_aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK.
      do 16 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact POST|]. split; [exact SZT|].
      split; [exact EL| exact EXT'].
  Qed.

  Lemma A_aef_extend_ge : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
    4096 <= n ->
    let n' := Z.min n 4096 in
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - AEF_EXT_STK -> HIGHMEM_LO <= lo -> bv_unsigned sp <= 2^47 ->
    bv_unsigned sp mod 16 = 0 ->
    rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
    bytes_at psegs m P src -> length src = Z.to_nat n' -> AddrAU.img_hi <= P -> P + n' <= lo ->
    (P + n' <= shadow_of (bv_unsigned sp - AEF_EXT_STK) \/ shadow_of (bv_unsigned sp) + 1 <= P) ->
    mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots m ->
    stk_shz0 psegs m (bv_unsigned sp) AEF_EXT_STK ->
    shz psegs m P n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n' ->
    shz psegs m PAEF_EXT n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m PAEF_EXT n' ->
    a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> 1 <= n -> P + n < 2^64 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG PAEF_EXT n' ->
    evtF psegs RNG (A_aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
  Proof.
    intros until n. intros C. cbv zeta. intros ST LO LOH SP47 SP16 EL EXT SRC LEN PIMG PLO PSH MI RT RTI SZS SZP AWP SZX AWX -> -> N1 PN
      RIMG RSTK RP WSP WSX.
    unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK in *.
    match type of EL with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_ext_len%Z in EL by reflexivity end.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    (*       LX over Z, so that no lia of this proof meets the unary nat 4096 *)
    assert (LX : Z.of_nat (length ext) = 4096)
      by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn [cells_wf cell_wf] in W; destruct W as [W _]; rewrite W; reflexivity).
    (* the shadow arithmetic of the two stack windows *)
    assert (SHA : shadow_of (bv_unsigned sp - (16 + 4096)) + 512 = shadow_of (bv_unsigned sp - 16)
                  /\ shadow_of (bv_unsigned sp - 16) + 2 = shadow_of (bv_unsigned sp) /\ nshz (bv_unsigned sp - 16 - 4096) 4096 = 512%nat
                  /\ 2147450880 <= shadow_of (bv_unsigned sp - (16 + 4096)) /\ shadow_of (bv_unsigned sp) + 1 <= bv_unsigned sp - (16 + 4096)).
    { clear - LO LOH SP47 SP16 RSP. (*       PSH's disjunction doubled every lia below *)
      unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold HIGHMEM_LO in LOH. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [apply Nat2Z.inj; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia|].
      split; Z.div_mod_to_equations; lia. }
    destruct SHA as (SHA1 & SHA2 & SHA3 & SHA4 & SHA5).
    (* memcpy's stack window, its zero shadow and the frame's two shadow bytes *)
    unfold stk_shz0 in SZS.
    pose proof (shz0_sub psegs m (bv_unsigned sp - (16 + 4096)) (16 + 4096) (bv_unsigned sp - 16 - 4096) 4096
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as SZK.
    pose proof (shz0_sub psegs m (bv_unsigned sp - (16 + 4096)) (16 + 4096) (bv_unsigned sp - 16) 16
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZS) as SZF.
    clear SZS.
    assert (NSZ : nshz (bv_unsigned sp - 16) 16 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Nat2Z.inj.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    unfold shz0 in SZF. rewrite NSZ in SZF. cbn [repeat] in SZF.
    destruct RTI as (RTI1 & RTI2 & RTI3).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in RTI1, RTI2, RTI3.
    pose proof (munch_refl [(bv_unsigned sp - (16 + 4096), bv_unsigned sp); (shadow_of (bv_unsigned sp - (16 + 4096)), shadow_of (bv_unsigned sp));
                            (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the frame's own window, for the facts the stores cannot carry *)
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MUf.
    (* mv a2,a0 ; lui a3,1 ; seqz a0,a0 ; bltu a1,a3 *)
    zstep. zstep. zstep. zstep.
    replace (P <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    destruct (Z.ltb_spec n 4096) as [N4|N4]; [exfalso; clear - N4 C; lia|].
    - (* n >= 4096: n' = 4096, the whole extension array is memcpy's destination.      (           ): the size is kept as
         the variable k (k = 4096 by K4), so no term carries the unary nat 4096 into the memcpy call (it cost 9.4 s u) *)
      brF_f B4. clear B4.
      assert (K4 : Z.min n 4096 = 4096) by lia.
      set (k := Z.min n 4096) in *. clearbody k.
      change (CB 4096 ext) with (CB (Z.to_nat 4096) ext) in EXT. rewrite <- K4 in EXT.
      (* lui a1,1 ; addi sp,-16 ; sd ra,8 ; sd s0,0 ; addi a0,-1 ; and s0,a0,a1 ; beqz s0 (not taken) *)
      zstep.
      carve_frame 16%nat ST. zstep. zstep. zstep. zstep. zstep.
      zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      aef_mc_pre sp P src k EXT SRC SZP SZX RT WM MUf ST SZK SHA3.
      aef_mc_cut RNG F fc sp lo P src k.
      all: aef_mc_side WM LEN STc SRC1 EXAc SZP1 SZX1 RT1 SZK1.
      aef_mc_post sp SRC1 SHA3 SZM.
      zstep. zstep.
      zstep. zstep. zstep. release_frame FR POST (bv_unsigned sp). zstep.
      rewrite (skipn_all2 ext) by lia. rewrite app_nil_r.
      rewrite K4 in PC. change (Z.to_nat 4096) with 4096%nat in PC.
      assert (SZT : stk_shz0 psegs m0 (bv_unsigned sp) (16 + 4096)).
      { unfold stk_shz0 in *. replace (bv_unsigned sp - (16 + 4096)) with (bv_unsigned sp + -16 - 4096) by lia.
        replace (16 + 4096) with (4096 + 16) by lia.
        apply shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia
                        | unfold shz0; rewrite SHA3; exact SZM|].
        replace (bv_unsigned sp + -16 - 4096 + 4096) with (bv_unsigned sp + -16) by lia.
        unfold shz0. rewrite NSZ. exact SZF. }
      apply evtF_done. unfold A_aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK.
      do 16 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact POST|]. split; [exact SZT|].
      split; [rewrite K4; exact EL| exact PC].
  Qed.

  Lemma A_aef_extend_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
    let n' := Z.min n 4096 in
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - AEF_EXT_STK -> HIGHMEM_LO <= lo -> bv_unsigned sp <= 2^47 ->
    bv_unsigned sp mod 16 = 0 ->
    rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
    bytes_at psegs m P src -> length src = Z.to_nat n' -> AddrAU.img_hi <= P -> P + n' <= lo ->
    (P + n' <= shadow_of (bv_unsigned sp - AEF_EXT_STK) \/ shadow_of (bv_unsigned sp) + 1 <= P) ->
    mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIF6a.rt_imem_slots m ->
    stk_shz0 psegs m (bv_unsigned sp) AEF_EXT_STK ->
    shz psegs m P n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n' ->
    shz psegs m PAEF_EXT n' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m PAEF_EXT n' ->
    a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> 1 <= n -> P + n < 2^64 ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG PAEF_EXT n' ->
    evtF psegs RNG (A_aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo el ext src P n.
    destruct (Z.ltb_spec n 4096) as [C|C].
    - exact (A_aef_extend_lt RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo el ext src P n C).
    - exact (A_aef_extend_ge RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo el ext src P n C).
  Qed.
End AefExt.
