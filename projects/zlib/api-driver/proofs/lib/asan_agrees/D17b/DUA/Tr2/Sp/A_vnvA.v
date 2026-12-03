(* reloc14 23b948f75d13759f6d4135ec0ca102e7 *)
(*        (ASan note walks, r0           ): dsl_vnote_v ([a1115]) on the dsl ASan image, in the footprint form, on the
   fake-frame path (a free class-3 slot makes __asan_stack_malloc_3 return a frame): the shared core of the arms' note
   site (dsl_note) and of the spine's notes (dsl_vnote, U0 / VOP). Pieces, each a walk with a continuation:
   - vnv_entryA ([a1115] .. __asan_stack_malloc_3): the 128-byte frame, sp realigned, the class-3 frame F3;
   - vnv_setupA ([a1115] .. jal vsnprintf): F3's header, the line's shadow pattern (vnv_shpat), the arguments;
   - vnv_minA, vnv_cntA, vnv_loopA, vnv_tailA: n = min(r, 239), out_bytes, the FNV fold, terse / cap, out_written,
     the jal fwrite;
   - vnv_relA ([a1115] .. ret): the release: f8 over the line's shadow, the retired magic, __asan_set_shadow_f5 over the
     frame's 64 shadow bytes, the slot flag cleared, the 12 saved registers back (         's A_armexitA pattern).
   dsl_vnote_v_specA composes them with vsnprintf (CalleeSnp6a.vsnprintf_run6a) and fwrite (CalleeFw6a.fwrite_run6a):
   implAM of (if vnote_emA then stdout_fwritex else mret tt), the post vnv_postA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeF6a CalleeSF6a AsanSetShF6a FrameA FrameOccA RtCellsHeapA CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_entryA A_armexitA A_minvA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.   (* r2:              's port, same names (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require U_vnote.   (* r2:      's DU Tr2 port (vnote_vmc, set_out_wf) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.   (* r2: placed in       (0c2e0884) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* (no override of Z.euclidean_division_equations_cleanup: lia cannot use the conditional equations it leaves) *)
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.

Definition A_DSL_VNOTE_V : Z := AddrA.f_dsl_vnote_v.               (** [a1115] *)
Definition A_VNV_REL : Z := (addr! (AddrA.f_dsl_vnote_v + 0x2a8)).  (** [a1115]: the release *)
(** the line's shadow pattern as the prologue writes it: left redzone f1, the 240 bytes, right redzone f3 *)
Definition vnv_shpat : list cell := map (fun x => C1 (Z_to_bv 8 x)) (repeat (-15) 4 ++ repeat 0 30 ++ repeat (-13) 10).
(** the saved registers at SPF - 96 (s10 .. s0, ra) *)
Definition vnv_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) : list cell :=
  [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(* A_entryA's cell-hiding pair: hide every cell fact but [H0] from the walk kit; carry the hidden ones back across the
   stores the munch fact [MU] tracks *)
Ltac vnv_hide_cells_but H0 :=
  repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => tryif constr_eq H H0 then fail else (let T := type of H in change (id T) in H)
  end.
Ltac vnv_unhide_cells MU :=
  repeat match goal with
  | H : id (rw_cells _ _ _ _) |- _ =>
      unfold id in H; eapply rw_cells_munch in H;
      [| exact MU
       | intros x Hx; cbn in Hx; cbn [outside]; split; [lia| exact I]]
  end.

Definition A_VNV_SMRET : Z :=(addr! (AddrA.f_dsl_vnote_v + 0x78)).  (** [a1115]: after [jal __asan_stack_malloc_3] *)

(** the window the entry's frame stores and stack_malloc_3 write: the stack below SPF and its shadow, the fake region
    and its shadow *)
Definition vnv_entW (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (lo SPF : Z) : list (Z * Z) :=
  [(lo, SPF); (shadow_of lo, shadow_of SPF);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ);
   (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L),
    shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ / 8)].

(** outside that window: outside stack_malloc_3's ranges and outside the carved real frame *)
Lemma vnv_entW_out : forall L lo SPF x, 0 <= lo -> lo + 4096 + 128 <= SPF -> SPF <= 2^47 ->
  outside (vnv_entW L lo SPF) x ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
       stk_out (SPF + -128) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) x
  /\ outside [(SPF + -128, SPF)] x.
Proof.
  intros L lo SPF x L0 LS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF + -128 - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF + -128 - 4096) + Z.of_nat (nshz (SPF + -128 - 4096) 4096) <= shadow_of SPF).
  { rewrite A_minvA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section ShzBack.
  Context {rc : runConstT}.

  (** the stack's zero shadow over [SPF - W, SPF) after the entry: its top 4096 + 128 bytes' shadow from stack_malloc's
      post, the rest untouched by the frame stores (stack bytes) and by stack_malloc (outside its ranges) *)
  Lemma vnv_shz0_back : forall L (m m0 m' : word -> option byte) lo SPF W,
    ATOP <= lo -> lo + W <= SPF -> 16384 <= W -> W mod 32 = 0 -> SPF mod 32 = 0 -> SPF <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    stk_shz0 psegs m SPF W -> munch [(SPF + -128, SPF)] m m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
       stk_out (SPF + -128) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) m0 m' ->
    stk_shz0 psegs m' (SPF + -128) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK ->
    stk_shz0 psegs m' SPF W.
  Proof.
    intros L m m0 m' lo SPF W LOA LOW W0 W32 SP32 SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    (* a stack-shadow piece [shadow P, shadow (P + len)) away from stack_malloc's ranges and the carved frame *)
    assert (PIECE : forall P len, SPF - W <= P -> P + len <= SPF -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF + -128 - 4096 \/ SPF + -128 <= P) ->
                      shz0 psegs m P len -> shz0 psegs m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (first [discriminate| Z.div_mod_to_equations; lia]).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (first [discriminate| Z.div_mod_to_equations; lia]).
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegs m' (SPF - W) (W - 4224)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegs m' (SPF + -128) 128).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SPF - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF + -128 - 4096) with (SPF - W + (W - 4224)) in SZ' by lia.
    pose proof (shz0_app psegs m' (SPF - W) (W - 4224) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace (SPF + -128) with (SPF - W + (W - 4224 + 4096)) in A3 by lia.
    pose proof (shz0_app psegs m' (SPF - W) (W - 4224 + 4096) 128 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (W - 4224 + 4096 + 128) with W in A123 by lia. exact A123.
  Qed.
End ShzBack.

Section VnvA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.

  (** [a1115] -> [a1115]: the real frame (128 bytes: a zero word, 24 free bytes, the 12 saves), the runtime cells' loads,
      __asan_stack_malloc_3(352) through FrameOccA (a free class-3 slot gives a fresh frame F3) *)
  Lemma vnv_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrA.img_hi <= lo -> ATOP <= lo -> lo + W <= SPF -> 16384 <= W -> W mod 32 = 0 -> SPF <= 2^47 -> SPF mod 32 = 0 ->
    stk psegs m lo SPF -> mem_inv psegs m -> shbase_ok psegs m -> uar_on psegs m ->
    rw_cells psegs m A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    AHEAPa L RNG st LB m -> EntryKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SPF <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 psegs m SPF W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LB 3 ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F3 : Z) (jr : list byte) (j0 j1 j2 : word) (jk : list byte)
            (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word),
       munch (vnv_entW L lo SPF) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
       mem_inv psegs m' -> stk psegs m' lo (SPF + -128) ->
       shbase_ok psegs m' -> uar_on psegs m' -> rw_cells psegs m' A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegs m' SPF W ->
       0 < F3 -> F3 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= F3 ->
       F3 + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F3
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) :: LB) m' ->
       shz0 psegs m' F3 512 -> shw psegs m' F3 512 ->
       rw_cells psegs m' F3 [C8 j0; C8 j1; C8 j2; CB 480 jk;
                             C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3))] ->
       rw_cells psegs m' (SPF + -128) (C8 (Z_to_bv 64 0) :: CB 24 jr :: vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
       Q (MS (mkR y1 (Z_to_bv 64 (SPF + -128)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128))
                  (Z_to_bv 64 F3) y11 y12 y13 y14 y15 y16 y17 x18 x19 x10 x21 x11 x13 x12 x25 (Z_to_bv 64 SHB) x27
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_VNV_SMRET) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_VNOTE_V) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP32 ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, A_entryA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_DSL_VNOTE_V, A_VNV_SMRET in *.
    pose proof (munch_refl [(SPF - 128, SPF)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 128%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beqz a2 (flag = 1): not taken ; li a0,352 ; jal __asan_stack_malloc_3 *)
    zstep. if_false. zstep. zstep.
    (* the heap after the 13 frame stores: they hit the thread stack, a client range (AI_frame) *)
    assert (HA1 : AHEAPa L RNG st LB m0).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m0 [(SPF - 128, SPF)] HA _ WM _).
      - replace (SPF - 128) with (SPF + -128) by lia. exact MU.
      - constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (SAL : (SPF + -128) / 32 * 32 = SPF + -128) by (Z.div_mod_to_equations; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (Z.land (SPF + -128) 18446744073709551584)) = SPF + -128).
    { rewrite land_m32 by lia. rewrite SAL. rewrite wa_unsigned by lia. reflexivity. }
    assert (ULD : Z.land (SPF + -128) 18446744073709551584 = SPF + -128) by (rewrite land_m32 by lia; exact SAL).
    rewrite ULD in *.
    eapply evtF_cut.
    { eapply (HSM L RNG st LB m0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 352 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - right; right; right; left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - (* the stack window's shadow: a sub-window of SZ, untouched by the frame stores *)
        unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegs m (SPF + -128 - 4096) 4096).
        { apply (shz0_sub psegs m (SPF - W) W); [lia|Z.div_mod_to_equations; lia|lia|Z.div_mod_to_equations; lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (first [discriminate| Z.div_mod_to_equations; lia]).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - (* the stack window is mapped: stk's bytes lie above the image, so they are the memory's own *)
        intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(Z.div_mod_to_equations; lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by (Z.div_mod_to_equations; lia).
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F' & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    (* what the call left alone: the image cells and the carved real frame, outside its ranges *)
    assert (DJ : forall x, (0 <= x < AddrA.img_hi \/ SPF + -128 <= x < SPF) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
                   stk_out (SPF + -128) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m0 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    (* the stack below the carved frame is still mapped: it only grew *)
    assert (ST' : stk psegs m' lo (SPF + -128)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in MI', SZ', SZF, SWF, FRC.
    (* the memory only grew: outside the carved frame by the call's growth, inside by the frame's cells at m' *)
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (A_armexitA.outside_decA [(SPF + -128, SPF)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegs m' (SPF + -128) _ |- _ =>
          eapply (A_armexitA.cells_someA m' (SPF + -128)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (vnv_entW_out L lo SPF (bv_unsigned x) LO0 ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact ST'.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - (* the whole window from SPF: the call's top window is restored, the rest untouched *)
      eapply (vnv_shz0_back L m m0 m' lo SPF W); try eassumption; lia.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FIN2. exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exact FRC.
    - exact FR.
  Qed.

  Lemma vnv_relA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SPF F' : Z) (hdr : word) (fv : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y26 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F' in
    AddrA.img_hi <= F' -> F' mod 64 = 0 -> F' + 512 <= SPF - 128 ->
    (shadow_of F' + 64 <= F' \/ F' + 512 <= shadow_of F') -> AddrA.img_hi <= shadow_of F' -> shadow_of F' + 64 <= SPF - 128 ->
    AddrA.img_hi <= FL -> FL + 1 <= SPF - 128 -> (FL + 1 <= F' \/ F' + 512 <= FL) ->
    (FL + 1 <= shadow_of F' \/ shadow_of F' + 64 <= FL) -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) :: LB) m ->
    rw_cells psegs m F' [C8 hdr] ->
    rw_cells psegs m (F' + 504) [C8 (Z_to_bv 64 FL)] ->
    rw_cells psegs m FL [C1 fv] ->
    rw_cells psegs m (shadow_of F') vnv_shpat ->
    rw_cells psegs m (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of F') 64 ->
    mem_inv psegs m ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG F' 512 -> rng RNG (shadow_of F') 64 -> rng RNG FL 1 ->
    rng RNG (SPF - 128) 128 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' -> AHEAPa L RNG st LB m' ->
       Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (SPF + -128)) x3 x4 y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128)) y10 y11 y12 y13
               y14 y15 y16 y17 (Z_to_bv 64 (shadow_of F')) (Z_to_bv 64 F') y20 y21 y22 y23 y24 (Z_to_bv 64 F') y26 x27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 A_VNV_REL) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG L st LB m SPF F' hdr fv x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y26 y28 y29 y30 y31 FR fc FL
           F0 F64 FBL SHS SH0 SHL FLI FLB FLF FLS SP47 SP32 HP HDR TAIL FLC SHC SAV MAPS MI RIMG RFR RFS RFL RSF K.
    unfold A_VNV_REL, vnv_saves, vnv_shpat in *. cbn [map repeat app] in SHC.
    pose proof (RTMS _ _ _ _ _ HP) as RTM.
    remember (shadow_of F') as SHF eqn:HSHF.
    pose proof (munch_refl [(F', F' + 8); (SHF + 4, SHF + 34)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; 30 x sb a0 into the line's shadow *)
    zstep.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    (* r2 (    sentence gate): 11-15's do 30 zstep, as 15 x 2 (a step costs more as the stores pile up) *)
    do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
    do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
    do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
    (* lui a0 ; addw a0 : the retired magic ; sd a0,0(s9) ; beqz s3 (not taken) ; li a1,64 ; mv a0,s2 ; jal *)
    zstep. zstep. zstep. zstep. brF_f Br. try clear Br. zstep. zstep. zstep.
    (* set_shadow's premises at the memory after the stores: the stored cells are mapped, the runtime cells lie below *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (GRk : forall x, m x <> None -> mk x <> None);
      [ intros x Hx; destruct (A_armexitA.outside_decA [(F', F' + 8); (SHF + 4, SHF + 34)] (bv_unsigned x))
          as [O|(l & h & IN & R)];
        [ rewrite (MU x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[]]]; injection E as <- <-;
          [ eapply (A_armexitA.cells_someA mk F'); [eassumption| exact F0| cbn [cells_size csize Nat.add]; lia]
          | eapply (A_armexitA.cells_someA mk SHF); [eassumption| exact SH0| cbn [cells_size csize Nat.add]; lia] ] ] |];
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mk SHF 64)
        by (intros x Hx; apply GRk; apply MAPS; exact Hx);
      assert (RTMk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset mk);
      [ destruct RTM as [C1 C2]; split;
        (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.cell_keep; [eassumption| lia| lia|];
         intros x Hx; split;
         [ unfold mrd; rewrite (MU (Mem.wa x)); [reflexivity|];
           rewrite Mem.wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia
         | intros W0; apply WM; exact W0 ]) |]
    end.
    eapply evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanSetShF6a.set_shadow_f5_run6aF RNG
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ SHF 64);
        rewrite ?unsigned_lit by lia;
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      all: first [ assumption | reflexivity | lia ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FIL3 & SO3 & GR3 & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in MI3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* the cells, the write set and the growth after the call (it wrote only the shadow range) *)
    lazymatch goal with M : munch _ m ?mk |- _ =>
      assert (MU3 : munch [(F', F' + 8); (SHF, SHF + 64); (FL, FL + 1)] m m3);
      [ intros x Hx; cbn [outside] in Hx; destruct Hx as (H1 & H2 & H3 & _);
        rewrite (SO3 x) by lia; apply M; cbn [outside]; repeat split; try exact I; lia |];
      assert (WM3 : wmono psegs m m3) by (intros x Hx; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR3); apply WM; exact Hx);
      assert (GR3' : forall x, m x <> None -> m3 x <> None) by (intros x H; apply GR3; apply GRk; exact H);
      assert (TAIL3 : rw_cells psegs m3 (F' + 504) [C8 (Z_to_bv 64 FL)]);
      [ eapply A_armexitA.rw_cells_agreeA; [eassumption|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (SAV3 : rw_cells psegs m3 (SPF + -96)
                       [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]);
      [ eapply A_armexitA.rw_cells_agreeA; [eassumption|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |];
      assert (FLC3 : rw_cells psegs m3 FL [C1 fv]);
      [ eapply A_armexitA.rw_cells_agreeA; [exact FLC|]; intros a Ha; cbn [cells_size csize Nat.add] in Ha;
        apply SO3; rewrite Mem.wa_unsigned by lia; lia |]
    end.
    (* the flag store from a fresh write set at m3 *)
    clear MU WM TAIL SAV FLC HDR SHC.
    change (id (munch [(F', F' + 8); (SHF, SHF + 64); (FL, FL + 1)] m m3)) in MU3.
    change (id (wmono psegs m m3)) in WM3.
    pose proof (munch_refl [(FL, FL + 1)] m3) as MU. pose proof (wmono_refl psegs m3) as WM.
    (* ld a0,504(s3) ; sb zero,0(a0) ; j *)
    zstep. zstep. zstep.
    (* add sp,s0,-128 ; the 12 loads ; add sp,sp,128 ; ret *)
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    apply evtF_done.
    unfold id in MU3, WM3.
    subst SHF.
    lazymatch goal with M : munch [(FL, FL + 1)] m3 ?mf |- _ =>
      assert (MUf : munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m mf);
      [ intros x Hx; pose proof Hx as Hx'; cbn [outside] in Hx'; destruct Hx' as (_ & _ & H3 & _);
        rewrite (M x) by (cbn [outside]; split; [exact H3| exact I]); apply MU3; exact Hx |];
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (A_armexitA.outside_decA [(FL, FL + 1)] (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (M x O); apply GR3'; exact Hx
        | cbn in IN; destruct IN as [E|[]]; injection E as <- <-;
          eapply (A_armexitA.cells_someA mf FL); [eassumption| exact FLI| cbn [cells_size csize Nat.add]; lia] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegs mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact MUf| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply MUf; cbn [outside]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia
    end.
  Qed.

  (** [a1115] -> [a1115] (the call of vsnprintf): F3 into the real frame (SPF - 104), the frame header (magic,
      descriptor, pc), the line's shadow pattern (vnv_shpat), the arguments (line = F3 + 32, 240, fmt, ap) *)
  Lemma vnv_setupA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SPF F3 : Z)
      (j0 j1 j2 FLW : word) (jk jr : list byte)
      (y1 x3 y5 y6 y7 x10 x11 x12 x13 y11 y12 y13 y14 y15 y16 y17 x18 x19 x21 x25 x27 y28 y29 y30 y31 : word)
      (x1 x8 x9 x20 x22 x23 x24 x26 : word) (FRG : bvmap 5 word) (fc : bv 32),
    0 < F3 -> F3 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
    F3 + 512 <= SPF + -128 -> ATOP + 4096 <= SPF -> SPF <= 2^47 -> SPF mod 32 = 0 ->
    shz0 psegs m F3 512 -> shw psegs m F3 512 ->
    rw_cells psegs m F3 [C8 j0; C8 j1; C8 j2; CB 480 jk; C8 FLW] ->
    rw_cells psegs m (SPF + -128) (C8 (Z_to_bv 64 0) :: CB 24 jr :: vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
    mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG F3 512 -> rng RNG (shadow_of F3) 64 -> rng RNG (SPF - 128) 128 ->
    (forall (m' : word -> option byte) (jr' : list byte) (a4 a5 a6 a7 t0 t1 t2 : word),
       munch [(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrA.a_dsl_vnote_v_3); C8 (Z_to_bv 64 A_DSL_VNOTE_V); CB 480 jk; C8 FLW] ->
       rw_cells psegs m' (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20) ->
       rw_cells psegs m' (SPF + -128)
         (C8 (Z_to_bv 64 0) :: CB 16 jr' :: C8 (Z_to_bv 64 F3) :: vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
       Q (MS (mkR (Z_to_bv 64 (addr! (AddrA.f_dsl_vnote_v + 0x1a8))) (Z_to_bv 64 (SPF + -128)) x3 (Z_to_bv 64 RATP_A) t0 t1 t2
                  (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128)) (Z_to_bv 64 (F3 + 32)) (Z_to_bv 64 240) x12 x13 a4 a5 a6 a7
                  (Z_to_bv 64 (shadow_of F3)) (Z_to_bv 64 F3) x10 (Z_to_bv 64 (F3 + 32)) x11 x13 x12 (Z_to_bv 64 F3)
                  (Z_to_bv 64 SHB) x27 y28 y29 y30 y31)
             FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_VSNPRINTF_TR) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (SPF + -128)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128))
               (Z_to_bv 64 F3) y11 y12 y13 y14 y15 y16 y17 x18 x19 x10 x21 x11 x13 x12 x25 (Z_to_bv 64 SHB) x27
               y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_VNV_SMRET) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros F0 F64 ABK FBL SPA SPH SP32 SZF SWF FRC FRM MI RIMG RFR RFS RFM K.
    unfold A_VNV_SMRET, A_DSL_VNOTE_V, vnv_saves in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F3) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK; lia. }
    (* the frame's shadow: 64 zero bytes, writable *)
    assert (SBR : AddrA.img_hi <= Z.shiftr F3 3 + SHB /\ Z.shiftr F3 3 + SHB + 64 <= SPF + -128 /\
                  (Z.shiftr F3 3 + SHB + 64 <= F3 \/ F3 + 512 <= Z.shiftr F3 3 + SHB)).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (N64 : nshz F3 512 = 64%nat).
    { unfold nshz. replace (Z.shiftr (F3 + 512 - 1) 3 - Z.shiftr F3 3 + 1) with 64; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegs m (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N64 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegs m (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)])) in SHC.
    pose proof (munch_refl [(SPF + -128, SPF); (F3, F3 + 24)] m) as MU2. pose proof (wmono_refl psegs m) as WM2.
    pose proof (munch_refl [(SPF + -128, SPF); (F3, F3 + 24); (Z.shiftr F3 3 + SHB, Z.shiftr F3 3 + SHB + 44)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* mv s3,a0 ; j ; mv s9,s3 ; bnez s3 (taken: the fake frame) *)
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    (* sd s9,24(s1) ; add s5 ; lui ; auipc ; auipc ; srl ; addw ; add ; add ; the three header stores *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* li a0,-15 ; add s2,s2,s10 *)
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegs mc (Z.shiftr F3 3 + SHB) [CB 64 (repeat (Z_to_bv 8 0) 64)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. change (shadow_of F3) with (Z.shiftr F3 3 + SHB) in RFS. set (SBa := Z.shiftr F3 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F3 3 + SHB)) by reflexivity.
    clearbody SBa.
    (* one C1 cell per shadow byte: each sb then hits its own cell *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegs mc SBa (repeat (C1 (Z_to_bv 8 0)) 64)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 64)] mc) as MU3; pose proof (wmono_refl psegs mc) as WM3 end.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    (* li a0,-13 *)
    zstep.
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    (* r2 (    sentence gate): 11-15's do 40, as 10 x 4 *)
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    do 4 (zstep; try rewrite le1_Z; try mem_after_store). do 4 (zstep; try rewrite le1_Z; try mem_after_store).
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E13 in SHC1.
    (* li a1,240 ; mv a0,s5 ; mv a2,s8 ; mv a3,s7 ; jal vsnprintf *)
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr F3 3 + SHB) with (shadow_of F3) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| eassumption| | eassumption].
    unfold vnv_shpat. cbn [map repeat app]. exact SHC1.
  Qed.
End VnvA.

Definition A_VNV_LOOP : Z := (addr! (AddrA.f_dsl_vnote_v + 0x214)).  (** [a1115]: the FNV loop head *)
Definition A_VNV_LOOPX : Z := (addr! (AddrA.f_dsl_vnote_v + 0x228)). (** [a1115]: after the loop *)

Lemma vnv_forall_skipn_hd : forall (P : Z -> Prop) (l : list Z) n b rest, Forall P l -> skipn n l = b :: rest ->
  P b /\ Forall P rest.
Proof.
  intros P l. induction l as [|x l IH]; intros n b rest H E.
  - destruct n; cbn in E; discriminate.
  - destruct n as [|n]; cbn in E.
    + injection E as <- <-. inversion H; subst. split; assumption.
    + inversion H; subst. eapply IH; [eassumption| exact E].
Qed.

Section LoopA.
  Context {rc : runConstT}.

  (** the FNV fold over the line, from byte i: a7 := line[i] ; a6 += 1 ; a4 := (a4 xor a7) * prime ; bne a6,a1 *)
  Lemma vnv_loopA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (D : Z) (line : list Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32) (k : nat) (i h : Z) (a7 : word),
    Forall (fun c => 0 <= c < 256) line -> rw_cells psegs m (D + i) (map (fun c => C1 (Z_to_bv 8 c)) (skipn (Z.to_nat i) line)) ->
    0 <= D -> D + zlength line < 2^47 ->
    rng RNG D (zlength line) -> 0 <= h < 2^64 ->
    Z.of_nat k + i = zlength line -> (0 < k)%nat -> 0 <= i ->
    (forall y17 : word,
       Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (D + zlength line)) x12 x13
                  (Z_to_bv 64 (DslBytes.fnv_fold h (skipn (Z.to_nat i) line))) (Z_to_bv 64 1099511628211)
                  (Z_to_bv 64 (D + zlength line)) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_VNV_LOOPX) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (D + zlength line)) x12 x13 (Z_to_bv 64 h)
               (Z_to_bv 64 1099511628211) (Z_to_bv 64 (D + i)) a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_VNV_LOOP) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m D line x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FRG fc k. induction k as [|k IH]; intros i h a7 BY BA D0 DB RD H0 KI K0 I0 K; [lia|].
    unfold A_VNV_LOOP, A_VNV_LOOPX in *.
    destruct (skipn (Z.to_nat i) line) as [|b rest] eqn:SK.
    { exfalso. assert (length (skipn (Z.to_nat i) line) = 0%nat) by (rewrite SK; reflexivity). rewrite length_skipn in H. unfold zlength in KI. lia. }
    assert (BB : 0 <= b < 256) by exact (proj1 (vnv_forall_skipn_hd _ _ _ _ _ BY SK)).
    assert (SK1 : skipn (Z.to_nat (i + 1)) line = rest).
    { replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn. rewrite SK. reflexivity. }
    assert (LR : Z.of_nat (length rest) = Z.of_nat k).
    { rewrite <- SK1. rewrite length_skipn. unfold zlength in KI. lia. }
    cbn [map] in BA.
    change (C1 (Z_to_bv 8 b) :: map (fun c : Z => C1 (Z_to_bv 8 c)) rest) with ([C1 (Z_to_bv 8 b)] ++ map (fun c : Z => C1 (Z_to_bv 8 c)) rest) in BA.
    apply rw_cells_app in BA. destruct BA as [BA1 BA2]. cbn [cells_size csize Z.of_nat Pos.of_succ_nat] in BA2.
    change (id (rw_cells psegs m (D + i + 1) (map (fun c : Z => C1 (Z_to_bv 8 c)) rest))) in BA2.
    assert (RP : rng RNG (D + i) 1) by (eapply ExecF.rng_sub; [exact RD| lia| lia]).
    remember (D + i) as P eqn:HP.
    zstep. zstep. zstep. zstep. zstep.
    assert (UB : bv_unsigned (Z_to_bv 8 b) = b) by (clear - BB; rewrite Z_to_bv_unsigned; first [apply bv_wrap_small | unfold bv_wrap, bv_modulus; apply Z.mod_small]; change (bv_modulus 8) with 256; lia).
    rewrite UB.
    assert (EH : Z_to_bv 64 (Z.lxor h b * 1099511628211) = Z_to_bv 64 (DslBytes.fnv_step h b)).
    { apply bv_eq. rewrite !Z_to_bv_unsigned. rewrite DslBytes.fnv_step_spec. unfold DslBytes.fnv_prime, DslBytes.two64.
      unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616. rewrite Zmod_mod. reflexivity. }
    rewrite EH.
    assert (HB : 0 <= DslBytes.fnv_step h b < 2^64).
    { rewrite DslBytes.fnv_step_spec. unfold DslBytes.two64. apply Z.mod_pos_bound. lia. }
    destruct k as [|k].
    - (* the last byte: a6 reaches the line's end *)
      brF_f Br. try clear Br.
      apply evtF_done.
      assert (RN : rest = []) by (destruct rest; [reflexivity| cbn in LR; lia]). rewrite RN in K.
      replace (Z_to_bv 64 (P + 1)) with (Z_to_bv 64 (D + zlength line)) by (f_equal; lia).
      unfold DslBytes.fnv_fold in K. cbn [fold_left] in K. apply K.
    - (* more bytes: around again *)
      brF_t Br. try clear Br.
      subst P. replace (D + i + 1) with (D + (i + 1)) in * by lia.
      eapply (IH (i + 1) (DslBytes.fnv_step h b)); [exact BY| | lia| lia| exact RD| exact HB| lia| lia| lia|].
      + rewrite SK1. unfold id in BA2. exact BA2.
      + intros y17. specialize (K y17). rewrite SK1. unfold DslBytes.fnv_fold in K |- *. cbn [fold_left] in K. exact K.
  Qed.
End LoopA.

Definition A_VNV_CNT : Z := (addr! (AddrA.f_dsl_vnote_v + 0x1c0)).  (** [a1115]: n in a2, the counters *)
Definition A_VNV_TERSE : Z := (addr! (AddrA.f_dsl_vnote_v + 0x234)). (** [a1115]: after the fold *)

Section CntA.
  Context {rc : runConstT}.

  (** a byte block as one C1 cell per byte *)
  Lemma vnv_cells_c1 : forall (m : word -> option byte) A n (bs : list Z),
    rw_cells psegs m A [CB n (F_fmt_fp_lib.zb bs)] -> rw_cells psegs m A (map (fun c => C1 (Z_to_bv 8 c)) bs).
  Proof.
    intros m A n bs H.
    assert (EB : cells_bytes (map (fun c => C1 (Z_to_bv 8 c)) bs) = F_fmt_fp_lib.zb bs).
    { clear H. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_bytes cbytes app]. unfold F_fmt_fp_lib.zb in *.
      cbn [map]. f_equal. exact IH. }
    assert (ES : cells_size (map (fun c => C1 (Z_to_bv 8 c)) bs) = length bs).
    { clear H EB. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_size csize length]. f_equal. exact IH. }
    assert (EW : cells_wf (map (fun c => C1 (Z_to_bv 8 c)) bs)).
    { clear H EB ES. induction bs as [|c bs IH]; [exact I|]. split; [exact I| exact IH]. }
    destruct H as ((WF & BA) & WR). cbn [cells_wf cell_wf] in WF. destruct WF as [WL _].
    split; [split|].
    - exact EW.
    - rewrite EB. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. exact BA.
    - rewrite ES. cbn [cells_size csize] in WR. unfold F_fmt_fp_lib.zb in WL. rewrite length_map in WL. subst n.
      rewrite Nat.add_0_r in WR. exact WR.
  Qed.

  (** [a1115] -> [a1115]: n = r in a2 (1 <= r <= 239): V's out_bytes += n (after its shadow check), then, when fold is
      set, the digest folds the line's n bytes (shadow check, the loop, the check again, the store) *)
  Lemma vnv_cntA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F3 vA fold : Z)
      (v : vmc) (lineb : list Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    1 <= zlength lineb <= 239 -> Forall (fun c => 0 <= c < 256) lineb -> 0 <= fold < 2^64 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 ->
    u8ro psegs m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) ->
    vA mod 8 = 0 -> AddrA.img_hi <= vA -> vA + 648 <= 2^47 -> amem_rng vA 648 ->
    rw_cells psegs m (F3 + 32) (map (fun c => C1 (Z_to_bv 8 c)) lineb) ->
    AddrA.img_hi <= F3 -> F3 + 512 <= 2^47 -> (F3 + 512 <= vA \/ vA + 648 <= F3) ->
    mem_inv psegs m ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 -> rng RNG (F3 + 32) 240 ->
    (forall (m' : word -> option byte) (y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA (set_out v (mv_out_bytes v + zlength lineb) (mv_out_written v)
                                (if fold =? 0 then mv_digest v else DslBytes.fnv_fold (mv_digest v) lineb)) ->
       munch [(vA + 144, vA + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (F3 + 32) (map (fun c => C1 (Z_to_bv 8 c)) lineb) ->
       u8ro psegs m' (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) ->
       Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 (Z_to_bv 64 (zlength lineb)) y13 y14 y15 y16 y17
                  x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (F3 + 32)) (Z_to_bv 64 fold) x23 x24 x25 (Z_to_bv 64 SHB) x27 x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_VNV_TERSE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (zlength lineb)) (Z_to_bv 64 (zlength lineb)) x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (F3 + 32)) (Z_to_bv 64 fold) x23 x24 x25 (Z_to_bv 64 SHB) x27
               x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_VNV_CNT) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros LR BY FO V WF OB SZV V8 VI VB VAM LN FI FB FV MI RV RSV RLN K.
    unfold A_VNV_CNT, A_VNV_TERSE in *.
    pose proof (wf_out_bytes v WF) as R1. pose proof (wf_digest v WF) as R4. unfold zu64 in R1, R4.
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(vA + 144, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (LNS : Z.of_nat (cells_size (map (fun c => C1 (Z_to_bv 8 c)) lineb)) = zlength lineb).
    { clear - lineb. unfold zlength. f_equal. induction lineb as [|c l IH]; [reflexivity|]. cbn [map cells_size csize length]. f_equal. exact IH. }
    pose proof LN as LN0.
    change (id (rw_cells psegs m (F3 + 32) (map (fun c => C1 (Z_to_bv 8 c)) lineb))) in LN, LN0.
    vat_open V.
    (* addi a0,s4,144 ; srl ; add : the shadow of out_bytes ; lbu ; bnez *)
    zstep. zstep. zstep. A_flag.vsh vA 144 SV ESV. A_u16.shz_rd SZV 18. zstep. zstep. if_false.
    (* ld a3,0(a0) ; add a3,a3,a2 ; sd a3,0(a0) : out_bytes += n ; beqz s6 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec fold 0) as [F0|F1].
    2:{ brF_f Br. try clear Br.
      zstep. zstep. zstep. A_flag.vsh vA 160 SV ESV. A_u16.shz_rd SZV 20. zstep. zstep. if_false.
      zstep. zstep. brF_f Br. try clear Br.
      zstep. zstep. zstep. zstep. zstep.
      unfold id in LN. eapply rw_cells_munch in LN; [| exact MU| intros x Hx; rewrite LNS in Hx; cbn [outside]; split; [lia| exact I]].
      replace (Z_to_bv 64 (F3 + 32)) with (Z_to_bv 64 (F3 + 32 + 0)) by (f_equal; lia).
      assert (LN' : rw_cells psegs m0 (F3 + 32 + 0) (map (fun c => C1 (Z_to_bv 8 c)) (skipn (Z.to_nat 0) lineb)))
        by (rewrite Z.add_0_r; exact LN).
      clear LN.
      eapply evtF_cut; [| intros ms' HQ; exact HQ].
      eapply (vnv_loopA (fun ms' => evtF psegs RNG Q ms') RNG m0 (F3 + 32) lineb) with (k := Z.to_nat (zlength lineb)) (i := 0) (h := mv_digest v) (a7 := x17) (x16 := Z_to_bv 64 0);
        [exact BY| exact LN'| lia| lia| eapply ExecF.rng_sub; [exact RLN| lia| lia]| exact R4| unfold zlength in *; lia| lia| lia|].
      intros y17. cbv beta. clear LN'.
      (* lbu a1,0(a3) : the digest's shadow again ; bnez ; sd a4,0(a0) : the digest *)
      zstep. zstep. if_false. zstep.
      apply evtF_done.
      replace (fold =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact F1).
      replace (Z_to_bv 64 (F3 + 32 + 0)) with (Z_to_bv 64 (F3 + 32)) by (f_equal; lia).
      unfold id in LN0. eapply rw_cells_munch in LN0; [| exact MU| intros x Hx; rewrite LNS in Hx; cbn [outside]; split; [lia| exact I]].
      cbn [skipn] in *.
      unfold id in ESV. subst SV.
      eapply K; first [exact MU | exact WM | exact MI | exact LN0 | eassumption | (vat_close; eassumption)]. }
    brF_t Br. try clear Br. subst fold.
    apply evtF_done.
    cbn [Z.eqb] in K.
    unfold id in LN0. eapply rw_cells_munch in LN0; [| exact MU| intros x Hx; rewrite LNS in Hx; cbn [outside]; split; [lia| exact I]].
    unfold id in ESV. subst SV.
    eapply K; first [exact MU | exact WM | exact MI | exact LN0 | eassumption | (vat_close; eassumption)].
  Qed.
End CntA.

Definition A_VNV_TAILW : Z := (addr! (AddrA.f_dsl_vnote_v + 0x2a4)).  (** [a1115]: jal fwrite *)

Section TailA.
  Context {rc : runConstT}.

  (** [a1115] -> the call of fwrite, or [a1115]: terse (V+60, after its shadow check), then the cap on out_written
      (V+152, checked twice), then out_written += n, stdout through the GOT (its target's shadow checked), fwrite's
      arguments (line, 1, n, stdout) *)
  Lemma vnv_tailA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F3 vA n : Z)
      (v : vmc)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    1 <= n <= 239 ->
    VAT psegs m vA v -> vmc_wf v -> mv_out_written v + 239 < 2^64 ->
    u8ro psegs m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) ->
    vA mod 8 = 0 -> AddrA.img_hi <= vA -> vA + 648 <= 2^47 -> amem_rng vA 648 ->
    rw_cells psegs m AddrA.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrA.d_stdout)] ->
    rw_cells psegs m AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
    u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0] ->
    mem_inv psegs m ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (shadow_of AddrA.d_stdout) 1 ->
    ((mv_terse v =? 0) && (mv_out_written v + n <=? 262144) = false ->
       forall (y0 y1 y3 y4 : word),
       Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 (Z_to_bv 64 n) y3 y4 x15 x16 x17
                  x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (F3 + 32)) x22 x23 x24 x25 (Z_to_bv 64 SHB) x27 x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_VNV_REL) fc None m (seg_rom psegs))) ->
    ((mv_terse v =? 0) && (mv_out_written v + n <=? 262144) = true ->
       forall (m' : word -> option byte) (y14 : word),
       VAT psegs m' vA (set_out v (mv_out_bytes v) (mv_out_written v + n) (mv_digest v)) ->
       munch [(vA + 152, vA + 160)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       u8ro psegs m' (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) ->
       rw_cells psegs m' AddrA.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrA.d_stdout)] ->
       rw_cells psegs m' AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
       u8ro psegs m' (shadow_of AddrA.d_stdout) [Z_to_bv 8 0] ->
       Q (MS (mkR (Z_to_bv 64 (addr! (AddrA.f_dsl_vnote_v + 0x2a8))) x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (F3 + 32)) (Z_to_bv 64 1) (Z_to_bv 64 n) (Z_to_bv 64 RSTDOUT) y14 x15 x16 x17
                  x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (F3 + 32)) x22 x23 x24 x25 (Z_to_bv 64 SHB) x27 x28 x29 x30 x31)
             FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.A6A_FWRITE_TR) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 n) x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (F3 + 32)) x22 x23 x24 x25 (Z_to_bv 64 SHB) x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_VNV_TERSE) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros NB V WF OW SZV V8 VI VB VAM GOT SOC SHO MI RV RSV RIMG RSHO KS KE.
    unfold A_VNV_TERSE, A_VNV_REL in *.
    pose proof (wf_out_written v WF) as R2. pose proof (wf_terse v WF) as R3. unfold zu64, zi31 in R2, R3.
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    (* r2 (              ): the stdout cell's shadow address is computed from AddrA, not written as an 11-15 literal *)
    let s := eval cbv in (shadow_of AddrA.d_stdout) in
    (assert (SHS : shadow_of AddrA.d_stdout = s) by reflexivity); rewrite SHS in SHO, RSHO;
    pose proof (munch_refl [(vA + 152, vA + 160)] m) as MU; pose proof (wmono_refl psegs m) as WM;
    assert (DSO : vA + 160 <= s \/ s + 1 <= vA + 152) by (unfold amem_rng, HIGHMEM_LO, SHB in VAM; lia).
    vat_open V.
    (* addi a0,s4,60 ; srl ; add ; lb : terse's shadow ; bnez *)
    zstep. zstep. zstep. A_flag.vsh vA 60 SV ESV. A_u16.shz_rd SZV 7. zstep. zstep. if_false.
    (* lw a0,0(a0) : terse ; bnez a0 *)
    zstep. zstep.
    rewrite (F_fmt_fp_lib.sx32_lit (mv_terse v)) by lia.
    destruct (Z.eq_dec (mv_terse v) 0) as [T0|T1].
    2:{ brF_t Br. try clear Br. apply evtF_done. apply KS.
        replace (mv_terse v =? 0) with false by (symmetry; apply Z.eqb_neq; exact T1). reflexivity. }
    brF_f Br. try clear Br.
    (* addi a0,s4,152 ; srl ; add ; lbu : out_written's shadow ; bnez *)
    zstep. zstep. zstep. A_flag.vsh vA 152 SV ESV. A_u16.shz_rd SZV 19. zstep. zstep. if_false.
    (* ld a1,0(a0) : out_written ; add a1,a1,a2 ; lui a4,0x40 ; bltu a4,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z_le_gt_dec (mv_out_written v + n) 262144) as [CAP|OVER].
    2:{ brF_t Br. try clear Br. apply evtF_done. apply KS.
        replace (mv_out_written v + n <=? 262144) with false by (symmetry; apply Z.leb_gt; lia).
        rewrite andb_false_r. reflexivity. }
    brF_f Br. try clear Br.
    (* lbu a3,0(a3) ; bnez ; auipc ; ld a3 (GOT) ; sd a1,0(a0) : out_written *)
    zstep. zstep. if_false. zstep. zstep. zstep.
    (* srl a0,a3,3 ; add ; lbu : stdout's shadow ; bnez ; ld a3 ; li a1,1 ; mv a0,s5 ; jal fwrite *)
    zstep. zstep. (let q := eval cbv in (AddrA.d_stdout / 8) in let s := eval cbv in (shadow_of AddrA.d_stdout) in change (q + SHB) with s).
    let s := eval cbv in (shadow_of AddrA.d_stdout) in
    pose proof (u8ro_read psegs _ s [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa (s + 0)) SHO eq_refl ltac:(cbn; lia) eq_refl) as RDS.
    rewrite Z.add_0_r in RDS.
    zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    apply evtF_done.
    assert (EM : (mv_terse v =? 0) && (mv_out_written v + n <=? 262144) = true).
    { rewrite T0. cbn [Z.eqb andb]. apply Z.leb_le. exact CAP. }
    unfold id in ESV. subst SV.
    eapply (KE EM); first [exact MU | exact WM | exact MI | eassumption | (vat_close; eassumption)].
  Qed.
End TailA.

Definition A_VNV_SNPRET : Z := (addr! (AddrA.f_dsl_vnote_v + 0x1a8)).  (** [a1115]: after [jal vsnprintf] *)

Section MinA.
  Context {rc : runConstT}.

  (** [a1115] -> [a1115]: r >= 0 (bltz not taken) ; n := min(r, 239) = r for 1 <= r <= 239 *)
  Lemma vnv_minA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (r : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    1 <= r <= 239 ->
    (forall y10 : word,
       Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 r) (Z_to_bv 64 r) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_VNV_CNT) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_VNV_SNPRET) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros RB K. unfold A_VNV_SNPRET, A_VNV_CNT in *.
    (* bltz a0 (not taken) ; mv a1,a0 ; li a0,239 ; mv a2,a1 ; bltu a1,a0 *)
    zstep. brF_f Br. try clear Br. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec r 239) as [E|NE].
    - brF_f Br. try clear Br. zstep. apply evtF_done. subst r. apply K.
    - brF_t Br. try clear Br. apply evtF_done. apply K.
  Qed.
End MinA.

(** the window dsl_vnote_v writes: the stack below the call's sp and its shadow, the fake region and its shadow, V's
    three output cells, stdout's FILE and buffer *)
Definition vnv_W (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (lo SPF vA : Z) : list (Z * Z) :=
  vnv_entW L lo SPF ++ [(vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)].

(** V's record after the note (U_vnote.vnote_vmc, restated: DU/Sp is not imported here) *)
Definition vnote_vmcA (fold : Z) (v : vmc) (l : list Z) (emitted : bool) : vmc :=
  set_out v (mv_out_bytes v + zlength l) (if emitted then mv_out_written v + zlength l else mv_out_written v)
          (if fold =? 0 then mv_digest v else DslBytes.fnv_fold (mv_digest v) l).
Definition vnote_emA (v : vmc) (n : Z) : bool := (mv_terse v =? 0) && (mv_out_written v + n <=? 262144).

(** the line's 30 shadow bytes (cells 4 .. 33 of the pattern) are zero *)
Lemma vnv_line_shz0 : forall `{rc : runConstT} (m : word -> option byte) F3, 0 <= F3 -> F3 mod 8 = 0 -> F3 + 512 <= 2^47 ->
  rw_cells psegs m (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20) -> shz0 psegs m (F3 + 32) 240.
Proof.
  intros rc m F3 F0 F8 FB H. unfold shz0.
  assert (N : nshz (F3 + 32) 240 = 30%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((F3 + 32 + 240 - 1) / 8 - (F3 + 32) / 8 + 1) with 30 by (Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N. replace (shadow_of (F3 + 32)) with (shadow_of F3 + 4)
    by (rewrite !A_minvA.shadow_of_div; Z.div_mod_to_equations; lia).
  unfold vnv_shpat in H. cbn [map repeat app] in H.
  change (rw_cells psegs m (shadow_of F3)
            ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))]
             ++ (repeat (C1 (Z_to_bv 8 0)) 30
                 ++ (repeat (C1 (Z_to_bv 8 (-13))) 10 ++ repeat (C1 (Z_to_bv 8 0)) 20)))) in H.
  apply rw_cells_app in H. destruct H as [_ H]. apply rw_cells_app in H. destruct H as [H _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ H) as B.
  cbn [repeat cells_bytes cbytes app] in B. unfold u8ro. exact B.
Qed.

(** a write window apart from the strings' range [AddrA.img_lo, CalleeSnp6a.A6A_RO_HI) and from its shadow
    [shadow_of AddrA.img_lo, shadow_of A6A_RO_HI + 1) (r2,                 11-15 wrote the three bounds as literals of its
    image; they are now the names of the r2 values) *)
Definition vnv_roapart (W : list (Z * Z)) : Prop :=
  Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI <= fst iv
                    /\ (snd iv <= shadow_of AddrA.img_lo
                        \/ shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI + 1 <= fst iv)) W.

(** r2: vnv_roapart's three bounds as numerals, for lia (computed from the names, never written): in goal and hypotheses;
    vnv_fall calls it, so the callers' 11-15 proofs of vnv_roapart goals stand unchanged *)
Ltac vnv_ro_lits :=
  let c := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI) in
  let b := eval vm_compute in (shadow_of AddrA.img_lo) in
  let a := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI in
  try change (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI) with c in *;
  try change (shadow_of AddrA.img_lo) with b in *;
  try change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI with a in *.

Lemma vnv_dj_ro : forall W A n, vnv_roapart W ->
  A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n HW HA; cbn [disjoint_from]; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn [fst snd] in F1. split; [lia| exact (IH A n F2 HA)].
Qed.
Lemma vnv_dj_rosh : forall W A n, vnv_roapart W -> shadow_of AddrA.img_lo <= A ->
  A + n <= shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI + 1 -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n HW H0 HA; cbn [disjoint_from]; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn [fst snd] in F1. split; [lia| exact (IH A n F2 H0 HA)].
Qed.

Section RoKit.
  Context {rc : runConstT}.

  Lemma vnv_astr_munch : forall RNG m m' W a s,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.astr_ok RNG m a s -> munch W m m' -> wmono psegs m m' ->
    vnv_roapart W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.astr_ok RNG m' a s.
  Proof.
    intros RNG m m' W a s (B & FA & A0 & AH & U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS) MU WM HW.
    (* r2: A6A_RO_HI stays folded (vnv_roapart names it) *)
    split; [| split; [exact FA| split; [exact A0| split; [exact AH|
             split; [| split; [| exact WS]]]]]].
    - change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in *. eapply bytes_at_transport; [exact B| exact MU|].
      apply vnv_dj_ro; [exact HW|].
      unfold F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length]. unfold zlength in AH. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      apply vnv_dj_rosh; [exact HW| |]; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.shad_div;
        unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, zlength in *; Z.div_mod_to_equations; lia.
    - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  Lemma vnv_aargs_munch : forall RNG m m' W slots args,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m slots args -> munch W m m' -> wmono psegs m m' ->
    vnv_roapart W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m' slots args.
  Proof.
    intros RNG m m' W slots args. revert slots.
    induction args as [|a args IH]; intros slots H MU WM HW; [destruct slots; exact I|].
    destruct slots as [|w slots];
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.aargs_ok] in H |- *; [destruct H|].
    destruct H as (HA & HR). split; [| exact (IH slots HR MU WM HW)].
    destruct a; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.aarg_ok] in *; try exact HA.
    eapply vnv_astr_munch; eassumption.
  Qed.
End RoKit.

(** two munch facts compose over a window that covers both *)
Lemma vnv_munch_trans : forall (W W1 W2 : list (Z * Z)) (m m1 m2 : word -> option byte),
  munch W1 m m1 -> munch W2 m1 m2 -> (forall x, outside W x -> outside W1 x /\ outside W2 x) -> munch W m m2.
Proof. intros W W1 W2 m m1 m2 M1 M2 H x Hx. destruct (H _ Hx) as [O1 O2]. rewrite (M2 x O2). apply M1. exact O1. Qed.

(** the entry's and the setup's windows, apart from .rodata and its shadow *)
Lemma vnv_roapart_entW : forall `{rc : runConstT} L lo SPF F3,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
  vnv_roapart (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]).
Proof.
  intros rc L lo SPF F3 LOA LS SH AF FK F3K. pose proof (@ATOP_lo rc) as AL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_roapart, vnv_entW. cbn [app].
  repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
  all: vnv_ro_lits.
  all: unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

(** the entry + setup window ends below SPF: anything at or above SPF is apart from it *)
Lemma vnv_dj_entW_above : forall `{rc : runConstT} L lo SPF F3 A n,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> SPF <= A -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
  disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH SA N0 FK F3K. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

(** the entry + setup window starts above the image: every image range is apart from it *)
Lemma vnv_dj_entW_img : forall `{rc : runConstT} L lo SPF F3 A n,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> 0 <= A -> A + n <= AddrA.img_hi -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
  disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH A0 AN N0 FK F3K. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

(** V's record and its zero shadow ride through a step that keeps the live blocks and the live fake frames' shadow
    (FrameA.fk_keep), when V lies in a live fake frame *)
Lemma vnv_fk_V : forall `{rc : runConstT} LB (m m' : word -> option byte) vA v cls FA fn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
  In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) FA fn) LB ->
  FA <= vA -> vA + 648 <= FA + fn -> 0 <= vA -> vA + 648 <= 2^47 ->
  VAT psegs m vA v -> VAT psegs m' vA v.
Proof.
  intros rc LB m m' vA v cls FA fn FK IN F0 F1 V0 V1 V. unfold VAT in *.
  eapply A_armexitA.rw_cells_agreeA; [exact V|]. intros a Ha. rewrite vcells_size in Ha. unfold VSIZE in Ha.
  apply FK; [lia|]. left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) FA fn).
  split; [exact IN|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
  lia.
Qed.

Lemma vnv_fk_Vsh : forall `{rc : runConstT} LB (m m' : word -> option byte) vA cls FA fn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
  In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) FA fn) LB ->
  FA <= vA -> vA + 648 <= FA + fn -> 0 <= vA -> vA mod 8 = 0 -> vA + 648 <= 2^47 ->
  u8ro psegs m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) -> u8ro psegs m' (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81).
Proof.
  intros rc LB m m' vA cls FA fn FK IN F0 F1 V0 V8 V1 U. unfold u8ro in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bytes_at_agreeL; [exact U|]. intros x Hx. rewrite repeat_length in Hx.
  change (Z.of_nat 81) with 81 in Hx.
  apply FK; [unfold SHB in *; rewrite Z.shiftr_div_pow2 in Hx by lia; change (2 ^ 3) with 8 in Hx; Z.div_mod_to_equations; lia|].
  right. exists (8 * (x - SHB)). split.
  - exists cls, FA, fn. split; [exact IN|].
    unfold SHB in *. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia.
  - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace (8 * (x - 2147450880)) with ((x - 2147450880) * 8) by lia. rewrite Z.div_mul by lia. lia.
Qed.

(** the entry + setup window misses the shadow byte of the stdout const (r2: named, not an 11-15 literal) *)
Lemma vnv_dj_entW_sho : forall `{rc : runConstT} L lo SPF F3 A n,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> A = shadow_of AddrA.d_stdout -> n = 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F3 (F3 + 512) ->
  disjoint_from (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) A n.
Proof.
  intros rc L lo SPF F3 A n LOA LS SH A0 N0 FK F3K. subst A n. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
  unfold vnv_entW. cbn [app disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma vnv_cells_mid : forall `{rc : runConstT} (m : word -> option byte) A pre c post,
  rw_cells psegs m A (pre ++ c :: post) -> rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros rc m A pre c post H. apply rw_cells_app in H. destruct H as [_ H].
  change (c :: post) with ([c] ++ post) in H. apply rw_cells_app in H. exact (proj1 H).
Qed.

(** a stack fact above the image survives anything that keeps every mapping (A_s0win.stk_wmono_hiS, restated) *)
Lemma vnv_stk_wmono : forall `{rc : runConstT} (m m' : word -> option byte) lo hi,
  stk psegs m lo hi -> wmono psegs m m' -> AddrA.img_hi <= lo -> stk psegs m' lo hi.
Proof.
  intros rc m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
  split; [exact WV'|].
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
  destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.

(** the rendered line, as the byte string fwrite reads *)
Lemma vnv_c1_bytes : forall `{rc : runConstT} (m : word -> option byte) A (bs : list Z),
  rw_cells psegs m A (map (fun c => C1 (Z_to_bv 8 c)) bs) -> bytes_at psegs m A (F_fmt_fp_lib.zb bs).
Proof.
  intros rc m A bs H.
  assert (EB : cells_bytes (map (fun c => C1 (Z_to_bv 8 c)) bs) = F_fmt_fp_lib.zb bs).
  { clear H. induction bs as [|c bs IH]; [reflexivity|]. cbn [map cells_bytes cbytes app]. unfold F_fmt_fp_lib.zb in *.
    cbn [map]. f_equal. exact IH. }
  destruct H as ((_ & BA) & _). rewrite EB in BA. exact BA.
Qed.

Lemma vnv_outside_app : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; cbn [app outside]; intros W2 x H; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH _ _ H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma vnv_munch3 : forall (W1 W2 W3 : list (Z * Z)) (m1 m2 m3 m4 : word -> option byte),
  munch W1 m1 m2 -> munch W2 m2 m3 -> munch W3 m3 m4 -> munch (W1 ++ W2 ++ W3) m1 m4.
Proof.
  intros W1 W2 W3 m1 m2 m3 m4 M1 M2 M3 x Hx. destruct (vnv_outside_app _ _ _ Hx) as [O1 O23].
  destruct (vnv_outside_app _ _ _ O23) as [O2 O3]. rewrite (M3 x O3), (M2 x O2). apply M1. exact O1.
Qed.

(** windows above the image miss every image range *)
Lemma vnv_dj_hi : forall (W : list (Z * Z)) A n,
  Forall (fun iv => AddrA.img_hi <= fst iv) W -> A + n <= AddrA.img_hi -> disjoint_from W A n.
Proof.
  intros W A n HW HA. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst] in Hab. split; [lia| exact IH].
Qed.

Lemma vnv_sof_hi : forall `{rc : runConstT} W (m m' : word -> option byte) so,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file m so -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => AddrA.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file m' so.
Proof.
  intros rc W m m' so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM HW.
  assert (D1 : disjoint_from W RSTDOUT 232) by (apply vnv_dj_hi; [exact HW| lia]).
  assert (D2 : disjoint_from W RSTDOUT_BUF 1024) by (apply vnv_dj_hi; [exact HW| lia]).
  exists flags, mode, tail, bufbytes.
  split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| exact D1]|].
  split; [exact F2|].
  split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| exact D2]|].
  exact (conj F4 (conj F5 F6)).
Qed.

Lemma vnv_ssp_hi : forall `{rc : runConstT} W (m m' : word -> option byte) c,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m c -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => AddrA.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m' c.
Proof.
  intros rc W m m' c [G1 G2] MU WM HW.
  assert (D1 : disjoint_from W OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp 8)
    by (apply vnv_dj_hi; [exact HW| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp; lia]).
  assert (D2 : disjoint_from W OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard 8)
    by (apply vnv_dj_hi; [exact HW| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard; lia]).
  split; [eapply rw_cells_transport; [exact G1| exact MU| exact WM| exact D1]|
          eapply rw_cells_transport; [exact G2| exact MU| exact WM| exact D2]].
Qed.

Lemma vnv_ashsafe_hi : forall W, Forall (fun iv => AddrA.img_hi <= fst iv) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe W.
Proof.
  intros W HW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
  repeat split; apply vnv_dj_hi; first [exact HW | lia].
Qed.

(** stdout's buffer region stays clean under windows apart from its shadow window
    [shad (r_rlo RBstdout), shad (r_rhi RBstdout)) (r2,                 the window's two ends are named; 11-15 wrote them as
    literals of its image) *)
Lemma vnv_rclean : forall `{rc : runConstT} W (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout ->
  munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)
                    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)
                       <= fst iv) W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rclean m' OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout.
Proof.
  intros rc W m m' [SH LT] MU WM HW. split; [| exact LT].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
  clear - HW. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hab.
  split; [lia| exact IH].
Qed.

(** r2: the two ends of that window as numerals, for lia at vnv_rclean's call sites (computed from AddrA, not written) *)
Ltac vnv_rb_lits :=
  let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in
  let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) with a;
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) with b.

Ltac vnv_fall := cbn [app]; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; vnv_ro_lits; lia.

Section SpecA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  Definition vnv_postA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st0 : PStateA) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) (lo SPF W vA fold : Z) (v : vmc)
      (l : list Z) (canary : word) (m : word -> option byte)
      (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit -> PStateA -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                            (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ munch (vnv_W L lo SPF vA) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo SPF /\ stk_shz0 psegs m' SPF W
      /\ VAT psegs m' vA (vnote_vmcA fold v l (vnote_emA v (zlength l)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file m' (psa_so st')
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m' canary
      /\ AHEAPa L RNG (psa_m st0) LB m'
      /\ (forall a, 0 <= a < 2^64 -> ~ (vA + 144 <= a < vA + 168) ->
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LB a
             \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB a' /\ a = shadow_of a') ->
            m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).

  (** dsl_vnote_v(V, fold, fmt = A, ap = VA) from a caller whose sp is SPF (32-aligned): the line vsnprintf renders
      (1 .. 239 bytes), V's counters advanced, the line written to stdout when V is neither terse nor over its cap *)
  Lemma dsl_vnote_v_specA : forall (RNG : footprint) L (st : PStateA) LB (m : word -> option byte)
      (SPF lo W vA fold A VA : Z) (v : vmc) (fmt : list Z) (slots : list word) (args : list PL.parg)
      (ps : list (list Z)) (r : Z) (canary : word)
      (x1 x3 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    let l := concat ps in
    (* the stack *)
    AddrA.img_hi <= lo -> ATOP + 4096 <= lo -> lo + W <= SPF -> 16896 <= W -> W mod 32 = 0 -> SPF <= 2^47 ->
    SPF mod 32 = 0 -> stk psegs m lo SPF -> stk_shz0 psegs m SPF W -> Callee6a.asan_win m (SPF - W) W ->
    (* the runtime and the heap *)
    mem_inv psegs m -> shbase_ok psegs m -> uar_on psegs m -> rw_cells psegs m A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m canary ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout ->
    AHEAPa L RNG (psa_m st) LB m -> EntryKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SPF <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LB 3 ->
    (* V: its record, its zero shadow, inside a live block *)
    VAT psegs m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    shz0 psegs m vA 648 -> vA mod 8 = 0 -> AddrA.img_hi <= vA -> vA + 648 <= 2^47 -> amem_rng vA 648 ->
    (exists cls FA fn, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) FA fn) LB
               /\ FA <= vA /\ vA + 648 <= FA + fn) ->
    0 <= fold < 2^64 ->
    (* stdout *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file m (psa_so st) ->
    rw_cells psegs m AddrA.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrA.d_stdout)] ->
    rw_cells psegs m AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
    u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0] ->
    (* the format and the arguments *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m ->
    bytes_at psegs m VA (u64s slots) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    zlength l = r -> 1 <= r <= 239 -> Forall (fun c => 0 <= c < 256) l ->
    SPF <= VA -> VA + 8 * zlength slots <= 2^47 ->
    frm0 fc ->
    (* the footprint *)
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    CalleeF6a.win_shad_rng RNG (SPF - W) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rrng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout ->
    rng RNG vA 648 -> rng RNG (shadow_of vA) 81 -> rng RNG (shadow_of AddrA.d_stdout) 1 ->
    rng RNG VA (8 * zlength slots) ->
    implAM RNG (if vnote_emA v (zlength l) then stdout_fwritex psa_so set_so_psa l else mret tt) st
      (vnv_postA L RNG st LB lo SPF W vA fold v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 fold) (Z_to_bv 64 A)
               (Z_to_bv 64 VA) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_DSL_VNOTE_V) fc None m (seg_rom psegs)).
  Proof.
    intros RNG L st LB m SPF lo W vA fold A VA v fmt slots args ps r canary
           x1 x3 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FRG fc l
           LOI LOA LOW W0 W32 SPH SP32 ST SZ AWS MI SHB0 UAR0 UGOT ASH SSP RCL HA LK FKR HTOP SMF
           V WF OB OW SZV V8 VI VB VAM VBLK FO SOF GOT SOC SHO FMT P1 PFX VAA AA PP FPC LR RB BY VAL VAH FRM
           RSTK RIMG RFK WSS RRB RV RSV RSHO RVA.
    apply implAM_from_evt.
    eapply (vnv_entryA AI HSM) with (lo := lo) (W := W); try eassumption; try lia.
    intros m1 F3 jr j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
           MU1 GR1 FK1 MI1 ST1 SHB1 UAR1 UGOT1 SZ1 F0 F64 ABK FIN1 FIN2 HA1 SZF SWF FRC FRA.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (FAB : F3 + 512 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK. lia. }
    assert (RF3 : rng RNG F3 512).
    { destruct RFK as (RF1 & _ & _). eapply ExecF.rng_sub; [exact RF1| lia| lia]. }
    assert (RS3 : rng RNG (shadow_of F3) 64).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
      eapply ExecF.rng_sub; [exact RF2| |]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RFM : rng RNG (SPF - 128) 128) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    cbv beta. apply implAM_from_evt.
    eapply vnv_setupA; try eassumption; try lia.
    intros m2 jr' a4 a5 a6 a7 t0 t1 t2 MU2 WM2 MI2 FRC2 SHC2 FRA2.
    cbv beta. apply implAM_from_evt.
    eapply (rw_cells_cb_split psegs m2 F3 _ _ 32 240) in FRC2; [| reflexivity| reflexivity].
    cbn in FRC2.
    pose proof (vnv_cells_mid m2 F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrA.a_dsl_vnote_v_3); C8 (Z_to_bv 64 A_DSL_VNOTE_V); CB 8 (firstn 8 jk)] _ _ FRC2) as LND.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in LND.
    change (Z.of_nat 32) with 32 in LND.
    (* the entry and setup windows, composed; apart from .rodata and its shadow *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG _ LB m HA) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    assert (MU12 : munch (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)]) m m2).
    { eapply vnv_munch_trans; [exact MU1| exact MU2|]. intros x Hx. unfold vnv_entW in *. cbn [app outside] in Hx |- *. lia. }
    assert (WM12 : wmono psegs m m2) by (intros x Hx; apply WM2; apply (ShadowKitA.wmono_grow psegs _ _ GR1); exact Hx).
    pose proof (vnv_roapart_entW L lo SPF F3 LOA ltac:(lia) SPH AF1 FKR ABK) as RO12.
    assert (GOT2 : rw_cells psegs m2 AddrA.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrA.d_stdout)]).
    { eapply rw_cells_transport; [exact GOT| exact MU12| exact WM12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]. }
    assert (SOC2 : rw_cells psegs m2 AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_transport; [exact SOC| exact MU12| exact WM12|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]. }
    assert (SHO2 : u8ro psegs m2 (shadow_of AddrA.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_transport; [exact SHO| exact MU12|]. cbn [length Z.of_nat Pos.of_succ_nat].
      let s := eval cbv in (shadow_of AddrA.d_stdout) in change (shadow_of AddrA.d_stdout) with s.
      eapply vnv_dj_entW_sho; [exact LOA| lia| exact SPH| reflexivity| reflexivity| exact FKR| exact ABK]. }
    assert (AS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU12| exact WM12|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
      repeat match goal with |- _ /\ _ => split end;
        (eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]). }
    assert (WD : CalleeF6a.win_shad_rng RNG (F3 + 32) 240).
    { clear - RS3 F64 F0 FAB AHI. unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RS3| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (WS2 : CalleeF6a.win_shad_rng RNG (SPF + -128 - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK)
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - WSS W0 LOW SPH SP32 W32 LOA. unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK in *.
      eapply ExecF.rng_sub; [exact WSS| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (SPF + -128) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - SZ1 MU2 W0 LOW SPH SP32 W32 LOA FAB ALO AHI F0 ABK.
      unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK in *.
      assert (H1 : shz0 psegs m1 (SPF + -128 - 16384) 16384)
        by (apply (shz0_sub psegs m1 (SPF - W) W); [lia| lia| lia| lia| lia| exact SZ1]).
      unfold shz0, u8ro in *. eapply bytes_at_munch; [exact H1| exact MU2|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (HN : Z.of_nat (nshz (SPF + -128 - 16384) 16384) = 2048).
      { rewrite A_minvA.nshz_val by lia. Z.div_mod_to_equations. lia. }
      assert (HI : Z.of_nat i < 2048) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN. cbn [outside].
      remember (Z.of_nat i) as zi eqn:EZI. clear EZI i. clear - HI HI0 FAB ALO AHI LOA LOW W0 SPH SP32 F0 ABK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK.
      rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
      repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
      repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
      repeat split; try exact I.
      all: lia. }
    assert (AW2 : Callee6a.asan_win m2 (SPF + -128 - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK)
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK).
    { clear - AWS WM12 W0 LOW SPH LOA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK.
      destruct AWS as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
      split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
      eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (AWD : Callee6a.asan_win m2 (F3 + 32) 240).
    { clear - SWF WM2 ABK F64 F0 FAB AHI. split.
      { unfold amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, SHB, HIGHMEM_LO in *. lia. }
      split; [lia|]. exists F3, (F3 + 320).
      split; [exact F64|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
      replace (F3 + 320 - F3) with 320 by lia.
      assert (SW3 : shw psegs m1 F3 320) by (eapply ShadowKitA.shw_sub; [| | | | | exact SWF]; lia).
      unfold shw in *. eapply wr_at_transport; [exact SW3| exact WM2]. }
    assert (PF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m2).
    { clear - PFX MU12 WM12 RO12. destruct PFX as (U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_PFX in *.
      split; [| split; [| exact WS]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU12|].
        apply vnv_dj_rosh; [exact RO12| |]; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.shad_div;
          unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_PFX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.A6A_RO_HI;
          Z.div_mod_to_equations; lia.
      - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| exact WM12]. }
    assert (SS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m2 canary).
    { pose proof SSP as [SG1 SG2]. split; (eapply rw_cells_transport; [eassumption| exact MU12| exact WM12|]);
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard;
        (eapply vnv_dj_entW_img; [exact LOA| lia| exact SPH| lia| lia| lia| exact FKR| exact ABK]). }
    eapply evtF_cut.
    { eapply (VSN RNG) with (D := F3 + 32) (n := 240) (A := A) (VA := VA) (lo := lo) (fmt := fmt) (slots := slots)
        (args := args) (ps := ps) (r := r) (canary := canary).
      (* r2 (    sentence gate): 11-15's "; rewrite ..; try reflexivity; try eassumption; try lia", as all: sentences *)
      all: rewrite ?unsigned_lit by lia.
      all: try reflexivity.
      all: try eassumption.
      all: try lia.
      all: try (eapply vnv_astr_munch; [exact FMT| exact MU12| exact WM12| exact RO12]).
      all: try (eapply vnv_aargs_munch; [exact AA| exact MU12| exact WM12| exact RO12]).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.VSN6A_STK; lia).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK; lia).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH; lia).
      all: try (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
      all: try (eapply ExecF.rng_sub; [exact RF3| lia| lia]).
      all: try (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]; cbn [disjoint_from];
                unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      all: try (apply shz0_shz; [lia| lia|]; change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs;
                eapply vnv_line_shz0; [lia| clear - F64; Z.div_mod_to_equations; lia| lia| exact SHC2]).
      all: try (change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs; eapply bytes_at_transport; [exact VAA| exact MU12|];
                eapply vnv_dj_entW_above; [exact LOA| lia| exact SPH| exact VAL| unfold zlength; lia| exact FKR| exact ABK]). }
    intros ms3 POST3.
    destruct POST3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc3 & junk3 & m3 & POST3).
    cbv zeta in POST3. destruct POST3 as (EMS3 & MU3 & WM3 & MI3 & FRM3 & FRG3 & ST3 & SSP3 & RW3).
    subst ms3.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in MU3, ST3 by lia.
    (* the rendered line: r = |l| <= 239 bytes *)
    subst r. change (concat ps) with l in RW3.
    assert (KL : Z.min (zlength l) (240 - 1) = zlength l) by lia. rewrite KL in RW3.
    rewrite firstn_all2 in RW3 by (unfold zlength in *; lia).
    assert (LN3 : rw_cells psegs m3 (F3 + 32) (map (fun c => C1 (Z_to_bv 8 c)) l)).
    { pose proof RW3 as RW3a.
      change (rw_cells psegs m3 (F3 + 32) ([CB (Z.to_nat (zlength l)) (F_fmt_fp_lib.zb l)]
                ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - zlength l)) junk3])) in RW3a.
      apply rw_cells_app in RW3a.
      eapply vnv_cells_c1. exact (proj1 RW3a). }
    (* V and its zero shadow at m3: kept by stack_malloc (live fake frame), apart from the setup's and vsnprintf's
       windows *)
    destruct VBLK as (cls & FA & fn & INV & FV0 & FV1).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SZV0 : u8ro psegs m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV. exact SZV. }
    pose proof (vnv_fk_V LB m m1 vA v cls FA fn FK1 INV FV0 FV1 ltac:(lia) VB V) as V1.
    pose proof (vnv_fk_Vsh LB m m1 vA cls FA fn FK1 INV FV0 FV1 ltac:(lia) V8 VB SZV0) as SZV1.
    assert (VF3 : F3 + 512 <= vA \/ vA + 648 <= F3).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INV)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3)
                   <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cls) FA fn)
        by (intro E; apply NIN; rewrite E; exact INV).
      specialize (DJ NE). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    pose proof (LK _ INV) as VAB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VAB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in VAB.
    assert (MU23 : munch ([(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] ++ [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)]) m1 m3).
    { eapply vnv_munch_trans; [exact MU2| exact MU3|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (V3 : VAT psegs m3 vA v).
    { unfold VAT in *. eapply rw_cells_munch; [exact V1| exact MU23|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
      cbn [app outside]. unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. try change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (SZV3 : u8ro psegs m3 (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK.
      unfold u8ro in *. eapply bytes_at_munch; [exact SZV1| exact MU23|]. intros i Hi. rewrite repeat_length in Hi.
      cbn [app outside]. unfold shadow_of, SHB. rewrite ?Z.shiftr_div_pow2 by lia. try change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    eapply vnv_minA; [lia|]. intros y10. cbv beta. apply implAM_from_evt.
    assert (RLN : rng RNG (F3 + 32) 240) by (eapply ExecF.rng_sub; [exact RF3| lia| lia]).
    assert (F3I : AddrA.img_hi <= F3) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK; lia).
    eapply vnv_cntA; try eassumption; try lia.
    intros m4 z10 z11 z12 z13 z14 z15 z16 z17 V4 MU4 WM4 MI4 LN4 SZV4.
    cbv beta. apply implAM_from_evt.
    (* the image facts the tail reads, at m4: past vsnprintf (stack and line windows) and the counters (V's cells) *)
    assert (MU34 : munch ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)]) m2 m4).
    { eapply vnv_munch_trans; [exact MU3| exact MU4|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (WM24 : wmono psegs m2 m4) by (intros x Hx; apply WM4; apply WM3; exact Hx).
    assert (GOT4 : rw_cells psegs m4 AddrA.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrA.d_stdout)]).
    { eapply rw_cells_munch; [exact GOT2| exact MU34|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      cbn [app outside]. repeat split; try exact I; lia. }
    assert (SOC4 : rw_cells psegs m4 AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)]).
    { eapply rw_cells_munch; [exact SOC2| exact MU34|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      cbn [app outside]. repeat split; try exact I; lia. }
    assert (SHO4 : u8ro psegs m4 (shadow_of AddrA.d_stdout) [Z_to_bv 8 0]).
    { unfold u8ro in *. eapply bytes_at_munch; [exact SHO2| exact MU34|]. intros i Hi. cbn [length] in Hi.
      let s := eval cbv in (shadow_of AddrA.d_stdout) in change (shadow_of AddrA.d_stdout) with s. cbn [app outside].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK.
      repeat split; try exact I; lia. }
    assert (WF1 : vmc_wf (set_out v (mv_out_bytes v + zlength l) (mv_out_written v)
                            (if fold =? 0 then mv_digest v else DslBytes.fnv_fold (mv_digest v) l))).
    { pose proof (wf_out_bytes v WF) as R1. pose proof (wf_out_written v WF) as R2. pose proof (wf_digest v WF) as R4.
      apply U_vnote.set_out_wf; [exact WF| unfold zu64 in *; lia| exact R2|].
      destruct (fold =? 0); [exact R4|]. unfold zu64 in *. apply KitFacts.fnv_fold_range. exact R4. }
    (* the heap at m4, with dsl_vnote_v's frame still live: every write since stack_malloc_3 was a client write *)
    assert (MU14 : munch (([(SPF + -128, SPF); (F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)] ++ [(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)])
                          ++ [(vA + 144, vA + 168)]) m1 m4).
    { eapply vnv_munch_trans; [exact MU23| exact MU4|]. intros x Hx. cbn [app outside] in Hx |- *. lia. }
    assert (WM14 : wmono psegs m1 m4) by (intros x Hx; apply WM4; apply WM3; apply WM2; exact Hx).
    assert (HA4 : AHEAPa L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F3
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) :: LB) m4).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m1 m4 _ HA1 MU14 WM14 _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      cbn [app]. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 3)) with 512. lia.
      - right. right. right. right. exists 3, F3, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 3)) with 512. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
      - left. left. split; lia.
      - right. left. eexists. split; [left; reflexivity|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 3)) with 512. lia.
      - right. left. eexists. split; [right; exact INV|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. lia. }
    (* the release's cells at m4: the slot flag (FrameFlagA), the header word and the flag pointer, the line's shadow
       pattern, the saves; all untouched since the setup (apart from vsnprintf's and the counters' windows) *)
    pose proof (FFLAG _ _ _ _ _ 3 F3 _ HA4 (or_introl eq_refl)) as (FLC & FLR & FLB & FLA & FLD & FLI & FLR1 & FLR2 & FLR3).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in FLC.
    pose proof (vnv_cells_mid m2 F3 [] _ _ FRC2) as HDR2. cbn [cells_size Z.of_nat] in HDR2. rewrite Z.add_0_r in HDR2.
    pose proof (vnv_cells_mid m2 F3 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrA.a_dsl_vnote_v_3); C8 (Z_to_bv 64 A_DSL_VNOTE_V);
                                     CB 8 (firstn 8 jk); CB 240 (firstn 240 (skipn 8 jk)); CB 232 (skipn 248 jk)] _ [] FRC2) as TL2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in TL2. change (Z.of_nat 504) with 504 in TL2.
    assert (SH2 : rw_cells psegs m2 (shadow_of F3) vnv_shpat) by (apply rw_cells_app in SHC2; exact (proj1 SHC2)).
    assert (SV2 : rw_cells psegs m2 (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
    { change (rw_cells psegs m2 (SPF + -128) ([C8 (Z_to_bv 64 0); CB 16 jr'; C8 (Z_to_bv 64 F3)]
                ++ vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)) in FRA2.
      apply rw_cells_app in FRA2. destruct FRA2 as [_ FRA2]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRA2.
      replace (SPF + -96) with (SPF + -128 + 32) by lia. exact FRA2. }
    assert (OUT34 : forall x, F3 <= x < F3 + 32 \/ F3 + 272 <= x < F3 + 512 \/ shadow_of F3 <= x < shadow_of F3 + 64
                              \/ SPF + -128 <= x < SPF -> outside ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)]) x).
    { intros x Hx. cbn [app outside].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK. unfold shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. try change (2 ^ 3) with 8 in *.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (HDR4 : rw_cells psegs m4 F3 [C8 (Z_to_bv 64 1102416563)])
      by (eapply rw_cells_munch; [exact HDR2| exact MU34| intros x Hx; apply OUT34; cbn in Hx; lia]).
    assert (TL4 : rw_cells psegs m4 (F3 + 504) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3))])
      by (eapply rw_cells_munch; [exact TL2| exact MU34| intros x Hx; apply OUT34; cbn in Hx; lia]).
    assert (SH4 : rw_cells psegs m4 (shadow_of F3) vnv_shpat).
    { eapply rw_cells_munch; [exact SH2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_shpat in Hx. cbn in Hx. lia. }
    assert (SHF4 : rw_cells psegs m4 (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
    { eapply rw_cells_munch; [exact SHC2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_shpat in Hx. cbn in Hx. lia. }
    assert (SV4 : rw_cells psegs m4 (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
    { eapply rw_cells_munch; [exact SV2| exact MU34|]. intros x Hx. apply OUT34. unfold vnv_saves in Hx. cbn in Hx. lia. }
    assert (MAP4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m4 (shadow_of F3) 64).
    { intros x Hx. eapply (A_armexitA.cells_someA m4 (shadow_of F3)); [exact SHF4| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|].
      unfold vnv_shpat. cbn. lia. }
    (* layout facts the release, fwrite and the post share *)
    pose proof ABK as ABKu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABKu.
    pose proof FKR as FKRu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FKRu.
    pose proof FLB as FLBu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FLBu.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
    (* r2 (              ): the image end's shadow is computed from AddrA.img_hi (11-15 wrote its own value) *)
    let sih := eval vm_compute in (shadow_of AddrA.img_hi) in
    assert (SF3 : sih <= shadow_of F3 /\ shadow_of F3 + 64 <= 17594332495872)
      by (clear - F3I FAB AHI F64; rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia);
    assert (SAF : sih <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L))
      by (clear - AF1; rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia);
    assert (SLO : sih <= shadow_of lo)
      by (clear - LOI; rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (SHFK : shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) <= shadow_of F3
                   /\ shadow_of F3 + 64 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                                           + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ / 8).
    { clear - FIN1 FIN2 F64. rewrite !A_minvA.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations. lia. }
    pose proof (FLD _ (or_intror INV)) as FLV.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FLV.
    assert (F3D : forall b, In b LB -> F3 + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= F3).
    { intros b INB. clear - HA1 INB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND.
      inversion ND as [|b0 LB0 NIN ND0]; subst.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA1
                    (or_introl eq_refl) (or_intror INB)) as DJ.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F3
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) <> b)
        by (intro E; apply NIN; rewrite E; exact INB).
      specialize (DJ NE).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 3)) with 512 in DJ. lia. }
    (* stdout's FILE and the stack-protector cells at m4: every window so far lies above the image *)
    assert (HW12 : Forall (fun iv => AddrA.img_hi <= fst iv) (vnv_entW L lo SPF ++ [(F3, F3 + 24); (shadow_of F3, shadow_of F3 + 44)])).
    { unfold vnv_entW. clear - LOI SLO AF1 SAF F3I SF3. vnv_fall. }
    assert (HW34 : Forall (fun iv => AddrA.img_hi <= fst iv) ([(lo, SPF + -128); (F3 + 32, F3 + 32 + 240)] ++ [(vA + 144, vA + 168)])).
    { clear - LOI F3I VI. vnv_fall. }
    assert (SOF4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file m4 (psa_so st)).
    { eapply vnv_sof_hi; [| exact MU34| exact WM24| exact HW34]. eapply vnv_sof_hi; [exact SOF| exact MU12| exact WM12| exact HW12]. }
    assert (SSP4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells m4 canary).
    { eapply vnv_ssp_hi; [exact SSP3| exact MU4| exact WM4|]. clear - VI. vnv_fall. }
    (* the release and the post, from [a1115] at a memory mr that differs from m4 at most in V's out_written cell and
       fwrite's windows (the skip path: mr = m4) *)
    assert (REL : forall (st' : PStateA) (mr : word -> option byte)
                    (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r26 r28 r29 r30 r31 : word),
        munch [(vA + 152, vA + 160); (lo, SPF + -128); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m4 mr ->
        wmono psegs m4 mr -> mem_inv psegs mr ->
        VAT psegs mr vA (vnote_vmcA fold v l (vnote_emA v (zlength l))) ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.stdout_file mr (psa_so st') ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.ssp_cells mr canary ->
        evtF psegs RNG (vnv_postA L RNG st LB lo SPF W vA fold v l canary m x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 tt st')
          (MS (mkR r1 (Z_to_bv 64 (SPF + -128)) x3 (Z_to_bv 64 RATP_A) r5 r6 r7 (Z_to_bv 64 SPF) (Z_to_bv 64 (SPF + -128))
                   r10 r11 r12 r13 r14 r15 r16 r17 (Z_to_bv 64 (shadow_of F3)) (Z_to_bv 64 F3) r20 r21 r22 r23 r24
                   (Z_to_bv 64 F3) r26 x27 r28 r29 r30 r31)
              Ft (Z_to_bv 64 A_VNV_REL) fc3 None mr (seg_rom psegs))).
    { intros st' mr r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r20 r21 r22 r23 r24 r26 r28 r29 r30 r31 MUr WMr MIr Vr SOr SSr.
      (* the heap at mr: V's cell, the stack, the FILE and the buffer are client ranges *)
      assert (HAr : AHEAPa L RNG (psa_m st)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F3
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) :: LB) mr).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG _ _ m4 mr _ HA4 MUr WMr _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
        - right. left. eexists. split; [right; exact INV|].
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. lia.
        - left. left. split; lia.
        - left. right. left. destruct ACI_FILE as (iv & IN & L1 & L2). exists iv. split; [exact IN|]. lia.
        - left. right. left. destruct ACI_BUF as (iv & IN & L1 & L2). exists iv. split; [exact IN|]. lia. }
      (* the release's cells at mr *)
      assert (OUTr : forall x, F3 <= x < F3 + 512 \/ shadow_of F3 <= x < shadow_of F3 + 64 \/ SPF + -128 <= x < SPF
                               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3 <= x
                                  < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3 + 1 ->
                     outside [(vA + 152, vA + 160); (lo, SPF + -128); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] x).
      { intros x Hx. cbn [outside].
        clear - Hx ABKu SF3 VAB FV0 FV1 VF3 FLBu FLA FLV LOA ALO FAB LOW W0.
        repeat split; try exact I; lia. }
      assert (HDRr : rw_cells psegs mr F3 [C8 (Z_to_bv 64 1102416563)])
        by (eapply rw_cells_munch; [exact HDR4| exact MUr| intros x Hx; apply OUTr; cbn in Hx; lia]).
      assert (TLr : rw_cells psegs mr (F3 + 504) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3))])
        by (eapply rw_cells_munch; [exact TL4| exact MUr| intros x Hx; apply OUTr; cbn in Hx; lia]).
      assert (FLCr : rw_cells psegs mr (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3) [C1 (Z_to_bv 8 1)]).
      { eapply rw_cells_munch; [exact FLC| exact MUr|]. intros x Hx. apply OUTr.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
      assert (SHr : rw_cells psegs mr (shadow_of F3) vnv_shpat).
      { eapply rw_cells_munch; [exact SH4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_shpat in Hx. cbn in Hx. lia. }
      assert (SHFr : rw_cells psegs mr (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
      { eapply rw_cells_munch; [exact SHF4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_shpat in Hx. cbn in Hx. lia. }
      assert (SVr : rw_cells psegs mr (SPF + -96) (vnv_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)).
      { eapply rw_cells_munch; [exact SV4| exact MUr|]. intros x Hx. apply OUTr. unfold vnv_saves in Hx. cbn in Hx. lia. }
      assert (MAPr : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mr (shadow_of F3) 64).
      { intros x Hx. eapply (A_armexitA.cells_someA mr (shadow_of F3)); [exact SHFr| unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; lia|].
        unfold vnv_shpat. cbn. lia. }
      assert (RQ1 : F3 + 512 <= SPF - 128) by (clear - FAB ALO LOA LOW W0; lia).
      assert (RQ2 : shadow_of F3 + 64 <= F3 \/ F3 + 512 <= shadow_of F3) by (clear - ABKu SF3; lia).
      assert (RQ3 : AddrA.img_hi <= shadow_of F3) by (clear - SF3; lia).
      assert (RQ4 : shadow_of F3 + 64 <= SPF - 128) by (clear - SF3 ALO LOA LOW W0; lia).
      assert (RQ5 : AddrA.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu; lia).
      assert (RQ6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3 + 1 <= SPF - 128)
        by (clear - FLA ALO LOA LOW W0; lia).
      assert (RQ7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3 + 1 <= F3
                   \/ F3 + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLR1 FLR2; lia).
      assert (RQ8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3 + 1 <= shadow_of F3
                   \/ shadow_of F3 + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 3 F3) by (clear - FLBu SF3; lia).
      eapply (vnv_relA AI FREL RTMS _ RNG L (psa_m st) LB mr SPF F3 (Z_to_bv 64 1102416563) (Z_to_bv 8 1)
                x1 x3 (Z_to_bv 64 RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); try eassumption.
      intros m5 k0 k1 k2 c0 c1 c2 c3 c4 c5 c6 c7 k3 k4 k5 k6 MU5 GR5 MI5 HA5.
      assert (WM5 : wmono psegs mr m5) by exact (ShadowKitA.wmono_grow psegs _ _ GR5).
      pose proof (vnv_munch3 _ _ _ m1 m4 mr m5 MU14 MUr MU5) as MU15.
      unfold vnv_postA. cbv beta.
      exists k0, k1, k2, c0, c1, c2, c3, c4, c5, c6, c7, k3, k4, k5, k6, Ft, fc3, m5.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      { (* every window lies in vnv_W *)
        eapply vnv_munch_trans; [exact MU1| exact MU15|]. intros x Hx. unfold vnv_W in Hx.
        destruct (vnv_outside_app _ _ _ Hx) as [O1 O2]. split; [exact O1|].
        unfold vnv_entW in O1. cbn [app outside] in O1, O2 |- *.
        clear - O1 O2 SHFK FIN1 FIN2 FLR1 FLR2 LOW W0. repeat split; try exact I; lia. }
      split.
      { intros x Hx. apply (ShadowKitA.wmono_grow psegs _ _ GR5). apply WMr. apply WM24. apply WM12. exact Hx. }
      split; [exact MI5|].
      split.
      { eapply vnv_stk_wmono; [exact ST| | exact LOI].
        intros x Hx. apply (ShadowKitA.wmono_grow psegs _ _ GR5). apply WMr. apply WM24. apply WM12. exact Hx. }
      split.
      { (* the stack's shadow: zero at m1 (the entry restored it), apart from every later window *)
        clear - SZ1 MU15 LOA ALO AHI LOW W0 W32 SPH SP32 ABKu F64 FAB VAB FV0 FV1 FLBu FLA.
        unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_munch; [exact SZ1| exact MU15|].
        intros i Hi. rewrite repeat_length in Hi.
        assert (HN : Z.of_nat (nshz (SPF - W) W) = W / 8).
        { rewrite A_minvA.nshz_val by lia. Z.div_mod_to_equations. lia. }
        assert (HI : Z.of_nat i < W / 8) by lia. pose proof (Nat2Z.is_nonneg i) as HI0. clear Hi HN.
        remember (Z.of_nat i) as zi eqn:EZI. clear EZI i.
        cbn [app outside]. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
      split.
      { (* V: apart from the release's windows *)
        unfold VAT in *. eapply rw_cells_munch; [exact Vr| exact MU5|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE in Hx.
        cbn [outside]. clear - Hx VF3 SF3 VAB FV0 FV1 FLV. repeat split; try exact I; lia. }
      split; [eapply vnv_sof_hi; [exact SOr| exact MU5| exact WM5| clear - ABKu SF3 FLBu; vnv_fall]|].
      split; [eapply vnv_ssp_hi; [exact SSr| exact MU5| exact WM5| clear - ABKu SF3 FLBu; vnv_fall]|].
      split; [exact HA5|].
      (* the heap's blocks and their fake shadows: kept by the entry (fk_keep), apart from every later window *)
      intros a Ha NV KB.
      rewrite (MU15 (Z_to_bv 64 a)); [apply FK1; [exact Ha| exact KB]|].
      rewrite unsigned_lit by lia.
      destruct KB as [(b & INB & B1 & B2) | (a' & (cls' & FA' & fn' & INF & A1 & A2) & EA)].
      - pose proof (LK _ INB) as BB. pose proof (F3D _ INB) as BF. pose proof (FLD _ (or_intror INB)) as BL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BB.
        cbn [app outside]. clear - B1 B2 BB BF BL NV ABKu SF3 LOA ALO LOW W0.
        repeat split; try exact I; lia.
      - subst a. pose proof (LK _ INF) as BB. pose proof (F3D _ INF) as BF.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in BB, BF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BB.
        cbn [app outside]. clear - A1 A2 BB BF NV ABKu FLBu F64 LOA ALO AHI LOW W0.
        rewrite !A_minvA.shadow_of_div in *. unfold SHB in *. Z.div_mod_to_equations.
        repeat match goal with Hd : ?a <> 0 -> _ |- _ => specialize (Hd ltac:(discriminate)) end.
        repeat match goal with Hd : ?a < 0 -> _ |- _ => clear Hd | Hd : ?a = 0 -> _ |- _ => clear Hd end.
        repeat split; try exact I; lia. }
    (* r2 (    speed,               ): the premises by name (11-15: try eassumption; try lia over the whole context) *)
    eapply vnv_tailA;
      [ clear - RB; lia| exact V4| first [exact WF1| eassumption]| first [exact OW| eassumption]| first [exact SZV4| eassumption]
      | exact V8| exact VI| exact VB| exact VAM| exact GOT4| exact SOC4| exact SHO4| exact MI4
      | exact RV| first [exact RSV| eassumption]| exact RIMG| exact RSHO| | ].
    - (* skip: V terse or over its cap: straight to the release *)
      intros EMF y0' y1' y3' y4'. cbv beta.
      assert (EM : vnote_emA v (zlength l) = false) by exact EMF. rewrite EM. apply implAM_ret.
      eapply REL; [apply munch_refl| apply wmono_refl| exact MI4| rewrite EM; exact V4| exact SOF4| exact SSP4].
    - (* emit: fwrite(line, 1, n, stdout), then the release *)
      intros EMT m' y14' V' MUV WMV MIV SZV' GOT' SOC' SHO'. cbv beta.
      assert (EM : vnote_emA v (zlength l) = true) by exact EMT. rewrite EM.
      assert (HWV : Forall (fun iv => AddrA.img_hi <= fst iv) [(vA + 152, vA + 160)]) by (clear - VI; vnv_fall).
      pose proof (vnv_sof_hi _ m4 m' _ SOF4 MUV WMV HWV) as SOFV.
      pose proof (vnv_ssp_hi _ m4 m' _ SSP4 MUV WMV HWV) as SSPV.
      assert (ASV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv m').
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [| exact MUV| exact WMV| exact (vnv_ashsafe_hi _ HWV)].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact AS2| exact MU34| exact WM24| exact (vnv_ashsafe_hi _ HW34)]. }
      assert (WM1 : wmono psegs m m1) by exact (ShadowKitA.wmono_grow psegs _ _ GR1).
      assert (RCLV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rclean m' OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout).
      { eapply vnv_rclean; [| exact MUV| exact WMV| clear - VAB FV0 FV1; vnv_rb_lits; vnv_fall].
        eapply vnv_rclean; [| exact MU14| exact WM14| clear - ABKu SF3 VAB FV0 FV1 LOA ALO LOW W0; vnv_rb_lits; vnv_fall].
        eapply vnv_rclean; [exact RCL| exact MU1| exact WM1|]. unfold vnv_entW. clear - LOA ALO SLO FKRu SAF. vnv_rb_lits. vnv_fall. }
      assert (STV : stk psegs m' lo (SPF + -128)).
      { eapply vnv_stk_wmono; [exact ST1| | exact LOI]. intros x Hx. apply WMV. apply WM14. exact Hx. }
      assert (BYV : bytes_at psegs m' (F3 + 32) (F_fmt_fp_lib.zb l)).
      { pose proof (vnv_c1_bytes m4 (F3 + 32) l LN4) as B4.
        eapply bytes_at_transport; [exact B4| exact MUV|]. unfold F_fmt_fp_lib.zb. rewrite length_map.
        cbn [disjoint_from]. split; [| exact I]. clear - VF3 RB. unfold zlength in RB. lia. }
      assert (SHFV : rw_cells psegs m' (shadow_of F3) (vnv_shpat ++ repeat (C1 (Z_to_bv 8 0)) 20)).
      { eapply rw_cells_munch; [exact SHF4| exact MUV|]. intros x Hx. unfold vnv_shpat in Hx. cbn in Hx. cbn [outside].
        clear - Hx SF3 VAB FV0 FV1. split; [lia| exact I]. }
      assert (SZLV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m' (F3 + 32) (zlength l)).
      { apply shz0_shz; [lia| lia|].
        apply (shz0_sub psegs m' (F3 + 32) 240); [lia| lia| lia| lia| lia|].
        eapply vnv_line_shz0; [lia| clear - F64; Z.div_mod_to_equations; lia| lia| exact SHFV]. }
      assert (AWV : Callee6a.asan_win m' (F3 + 32) (zlength l)).
      { destruct AWD as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
        split; [clear - AMR RB; unfold amem_rng in *; lia|]. split; [lia|]. exists RLO, RHI.
        split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|].
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
        eapply wr_at_transport; [exact SW| intros x Hx; apply WMV; apply WM24; exact Hx]. }
      assert (RSTV : rng RNG lo (SPF + -128 - lo)) by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
      assert (RLV : rng RNG (F3 + 32) (zlength l)) by (eapply ExecF.rng_sub; [exact RLN| lia| lia]).
      assert (WDV : CalleeF6a.win_shad_rng RNG (F3 + 32) (zlength l)).
      { clear - WD RB F64. unfold CalleeF6a.win_shad_rng in *. eapply ExecF.rng_sub; [exact WD| lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      eapply implAM_post_evt.
      { eapply (FWR (fun s so => psa_get_set so s) (fun s so so' => psa_set_set so' so s) RNG)
          with (bs := l) (p := F3 + 32) (lo := lo) (canary := canary); rewrite ?unsigned_lit by lia;
          try reflexivity; try eassumption.
        all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.FW_STK; lia).
        all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH; lia).
        all: try lia.
        }
      intros u st' ms' POST. destruct u.
      destruct POST as (k0 & k1 & k2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & k3 & k4 & k5 & k6 & m'' & EMS & MUF & WMF & MIF & STF & SOF5 & SSF).
      subst ms'. rewrite ?unsigned_lit in MUF by lia.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 A_VNV_REL)
          by (unfold A_VNV_REL; symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      eapply REL.
      + eapply vnv_munch_trans; [exact MUV| exact MUF|]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto.
      + intros x Hx. apply WMF. apply WMV. exact Hx.
      + exact MIF.
      + rewrite EM. unfold VAT in *. eapply rw_cells_munch; [exact V'| exact MUF|]. intros x Hx. rewrite vcells_size in Hx.
        unfold VSIZE in Hx. cbn [outside]. clear - Hx VAB FV0 FV1 LOA ALO LOW W0. repeat split; try exact I; lia.
      + exact SOF5.
      + exact SSF.
  Qed.
End SpecA.
