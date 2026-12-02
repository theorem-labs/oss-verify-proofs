(*           (               ;                ,            's cut                        ),             the NON-WALK part of
   dsl_serialize's entry and epilogue on the AU pin (409 instructions; bytecmp: dsl_serialize DIFFERS from 11-15), written
   afresh by symbol + offset on the AU listing, with the 11-15 text D17b/Both/DUA/Sp/A_serEntA.v (       /       ) as the
   model: the same names, the AU numbers.
   What differs from 11-15 (read on f_dsl_serialize + 0x0 .. + 0x144 and + 0x540 .. + 0x61c):
   - the REAL frame is 128 bytes (11-15: 160): the zero word at SP0 - 128, a 16-byte gap, the thirteen saves at
     SP0 - 104 .. SP0 - 8 as before; the frame base F0 goes to s1 + 16 (11-15: s1 + 48);
   - the fake frame is CLASS 1 (+ 0x78 jal __asan_stack_malloc_1; 11-15: class 2), 128 bytes, 16 shadow bytes (11-15: 256
     and 32); its slot flag word is its last word, F0 + 120;
   - the code points: the dispatch + 0x134, the epilogue + 0x540, kind 1 / 2 + 0x2dc, kind 3 + 0x2f4, kind 4 + 0x148.
   The walks are in A_serEntAW.v. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_SER : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize.
(** after [jal __asan_stack_malloc_1] at + 0x78 *)
Definition A_SER_SMRET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x7c)).
(** the kind dispatch: [bltu a1 (= kind - 1), a0 (= 2)] *)
Definition A_SER_DISP : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x134)).
(** the shared epilogue: the retired magic, the fake frame's release, the restores *)
Definition A_SER_REL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x540)).
(** K_RAW / K_ZBUF: one dsl_ser_bytes, a0 := 0 *)
Definition A_SER_BYTES : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x2dc)).
(** the return point of RAWZ's [jal dsl_ser_bytes] *)
Definition A_SER_BYTES_RET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x2ec)).
(** kind 3 (K_DEF) *)
Definition A_SER_K3 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x2f4)).
(** kind 4 (K_INF) *)
Definition A_SER_K4 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize + 0x148)).

(** the saved registers at SP0 - 104 (s11 .. s0, ra) *)
Definition ser_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

(** the shadow of the class-1 frame F0 (16 bytes) as the setup leaves it (+ 0xec .. + 0x130): f1 x4 (the header), then
    the six 8-byte locals at F0 + 32, + 48, + 64, + 80, + 96, + 112, each out of scope (f8), with the gap f2 after each
    of the first five and f3 after the sixth *)
Definition ser_shpat : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  map (fun x => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 x))
    [-15; -15; -15; -15; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -13].

(** a word cell seen as its eight bytes (the frame slot s1 + 16 is the zero word or a gap word, by sp's alignment) *)
Lemma rw_cells_c8_cb8 : forall (m : word -> option byte) A (w : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w))].
Proof.
  intros m A w [[_ B] W]. split; [split|].
  - split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.length_le8 w)| exact I].
  - exact B.
  - exact W.
Qed.

(** outside the entry's window: outside stack_malloc_1's ranges and outside the carved real frame *)
Lemma ser_entW_out : forall L lo SP0 SPF x, 0 <= lo -> lo + 4096 <= SPF -> SPF + 128 <= SP0 -> SP0 <= 2^47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SP0) x ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) x
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(SP0 + -128, SP0)] x.
Proof.
  intros L lo SP0 SPF x L0 LS FS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF - 4096) + Z.of_nat (nshz (SPF - 4096) 4096) <= shadow_of SP0).
  { rewrite A_minvA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section SerShz.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the stack's zero shadow over [SP0 - W, SP0) after the entry (over the 128-byte frame) *)
  Lemma ser_shz0_back : forall L (m m0 m' : word -> option byte) lo SP0 SPF W,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> SP0 - W + 4096 < SPF -> (SP0 - W) mod 32 = 0 -> SP0 mod 16 = 0 -> SPF mod 32 = 0 ->
    SPF + 128 <= SP0 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP0 + -128, SP0)] m m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) m0 m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SP0 W.
  Proof.
    intros L m m0 m' lo SP0 SPF W LOA LOW WS W32 SP16 SF32 SFB SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SP0 - W <= P -> P + len <= SP0 -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF - 4096 \/ SPF <= P) ->
                      shz0 psegs m P len -> shz0 psegs m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W))).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegs m' SPF (SP0 - SPF)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF - 4096) with (SP0 - W + (SPF - 4096 - (SP0 - W))) in SZ' by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W)) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace SPF with (SP0 - W + (SPF - 4096 - (SP0 - W) + 4096)) in A3 at 1 by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W) + 4096) (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (SPF - 4096 - (SP0 - W) + 4096 + (SP0 - SPF)) with W in A123 by lia. exact A123.
  Qed.
End SerShz.
