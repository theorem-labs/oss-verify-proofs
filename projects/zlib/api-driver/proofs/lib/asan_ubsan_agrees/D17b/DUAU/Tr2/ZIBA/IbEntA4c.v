(*                      SPEED CARRY (proof only; my share,                   ): the speed edition of the placed ASan twin                        (           ,                /       ) carried onto my AU port by a normalised 3-way merge (                 /              Require-only,                and prefix conflicts resolved to my lines); the comment line just below is that ASan edition's header. Needs my carried IbEntA3 (its global disj1_lia / keep_ar / lia_ka). The SAME check (About / Print under Set Printing All after End Section) runs before publication. *)
(*      SPEED EDITION (           ,           , proof only, statements SAME): IbEntA3's disj1_lia with a targeted second stage (the one hidden separation naming both bases), this text only (#[local]), one carry per sentence; zify flag line #[local] (           ) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* unit-d (Both/ layer,           ;             's                                    , a NEW both text in the
   place of           's ASan ZIBA/IbEntA4c): from __asan_stack_malloc_0's return (+ 0x80) to the dispatch head
   (+ 0x388) on the both image, with the loop's invariant at the start state. The call's memory at the return
   [ib_callmemA] lists what the walk and IBMEM read (the ASan text's list, with IbEntA1's four argument slots
   352 / 360 / 448 / 456 where the ASan text had its one slot 432); IbEntA3.ib_entry_b's six write ranges (the frame
   is [FA, FA + 504) on this image) miss every one of them, so IBMEM holds at the head for InfBackStart.ib_start.
   The both IBMEM keeps put in the frame cell FA + 328 (the entry writes the window there) and left in FA + 376;
   IBHEAD is a7 = NF + 32, t3 = 2; IBVARS is hold = s9, bits = s5, have = s8. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackStart.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the shadow of [P, P + len) misses the 8 shadow bytes of a 32-aligned 64-byte frame N it is apart from *)
Lemma sh_nf_apart : forall N P len, N mod 32 = 0 -> 0 <= P -> 0 < len -> 0 <= N -> (P + len <= N \/ N + 64 <= P) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of N, 8)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len)).
Proof.
  intros N P len HN HP0 Hl HN0 D y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Lemma amem_sub : forall a n b k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> a <= b -> b + k <= a + n -> 0 <= k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng b k.
Proof. intros a n b k H H1 H2 H3. unfold amem_rng in *. lia. Qed.

(* a client cell (cells) of the old memory, carried past a write list *)
Ltac ctr AG X := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AG | disjL | lia | lia | exact X].
Ltac cstr AG X := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_agree_out; [exact AG | disjL | lia | lia | lia | exact X].
(*      SPEED EDITION (           , proof only; this text only, #[local]): IbEntA3's disj1_lia with one more stage
   second: the hidden separation that names BOTH the cell's base and the write's base, unfolded, with the arithmetic
   facts (keep_ar). IbEntA3's stages follow unchanged. (c26 Ltac profile of the carries: 98% of their time was the stage
   that tries every hidden separation with keep_ar + lia.) *)
Local Ltac base_of e := lazymatch e with ?x + _ => base_of x | ?x - _ => base_of x | _ => e end.
#[local] Ltac disj1_lia ::=
  let y := fresh "y" in let Hy := fresh "Hy" in let Hin := fresh "Hin" in
  intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
  first [ solve [ clear - Hy Hin; lia ]
        | lazymatch type of Hy with
          | ?a <= _ < _ =>
              lazymatch type of Hin with
              | ?b <= _ < _ =>
                  let ba := base_of a in
                  let bb := base_of b in
                  match goal with
                  | D : hid ?P |- _ =>
                      lazymatch P with
                      | context [ba] =>
                          lazymatch P with
                          | context [bb] => unfold hid in D; solve [ revert D; keep_ar; lia ]
                          end
                      end
                  end
              end
          end
        | match goal with D : hid _ |- _ => unfold hid in D; solve [ clear - Hy Hin D; lia ] end
        | lia_ka
        | match goal with D : hid _ |- _ => unfold hid in D; revert D; keep_ar; lia end
        | lia | match goal with D : hid _ |- _ => unfold hid in D; lia end ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section EntA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Hypothesis CSPe : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_R0 v).
  Local Abbreviation NIN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NIN v). Local Abbreviation NN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NN v). Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v).
  Local Abbreviation INN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INN v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).

  (** the call's memory at __asan_stack_malloc_0's return *)
  Definition ib_callmemA (Mm : word -> option byte) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (bytes : list Z)
             (ic : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear Mm
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (ZP + 56) 8 S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm ZP 8 NIN /\ (NIN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (ZP + 8) 4 NN)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 72) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize ist) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 88) 8 W
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 80) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext ist) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 7160) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane ist)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens ist))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work ist))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes ist))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm W 1 1 WN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm NIN 1 1 NN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list bytes))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm CP 8 INP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 12) 4 (if fst ic then 1 else 0)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total oc) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 24) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls oc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_stopped oc) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (CP + 40) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h oc)
    /\ (fst ic = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm INP 1 1 INN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list (snd ic))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (FA + 352) 8 CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (FA + 360) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_out
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (FA + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (FA + 456) 8 CP
    /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm FA (sp - FA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm NF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_NFR /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm ZP 112
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm W WN /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm CP 48 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mm (CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm ZP 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm CP 48 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm W WN
    /\ (0 < INN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm INP INN) /\ (0 < NN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm NIN NN)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX 2048 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX 128 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER 38
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA Mm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mm
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win Mm W WN /\ (0 < INN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win Mm INP INN) /\ (0 < NN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win Mm NIN NN).

  (** the six ranges ib_entry_b writes *)
  Definition ib_ent6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
    [(FA, 504); (NF, 40); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF, 8); (ZP + 48, 8); (S + 8, 8); (S + 76, 4)].

  Lemma ib_entryA : forall (Mm : word -> option byte) (R : bvmap 5 word) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr)
      (in_null : bool) (bytes : list Z) (ic : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst),
    (* the registers at + 0x80 (IbEntA1's both post, then __asan_stack_malloc_0's return) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    (in_null = true <-> NIN = 0) -> NN = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bytes -> INN = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd ic) -> WN = 32768 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start_ok ist win in_null bytes ic oc -> ib_callmemA Mm ist win bytes ic oc ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA.IbEntA1.pcb_ret0) Mm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start ist win in_null bytes ic oc) NIN M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start ist win in_null bytes ic oc)) R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start ist win in_null bytes ic oc)) R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackStart.ib_start ist win in_null bytes ic oc))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ib_ent6 Mm M' /\ (forall x : word, Mm x <> None -> M' x <> None).
  Proof using C CSPe FP.
    intros Mm R ist win in_null bytes ic oc H2 H8 H9 H10 H18 H23 H3 H4 HN HNN HINN HWN SO CM.
    pose proof SO as (A1 & A2 & A3 & AR & Ws & Wn & Sn & Wl & Wb & Nb & N1 & Fb & Fi & In & Il & Ot & Oc & Oh & St).
    destruct CM as (Mrod & CZS & CZN & CZA & CWS & CWP & CWN & CSN & CL & CWk & CC & CWin & CIn & CI0 & CI8 & CI12
                    & CT & CCa & CSt & CH & CINP & C352 & C360 & C448 & C456 & SV & MF & MN & MSN & MZ & MS & MW & MC
                    & MCs & SG & SVr & ShS & ShZ & ShC & ShW & ShI & ShN & ShL & ShD & ShO & ShK & RT & MI & AWW & AWI
                    & AWN).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_NI & Am_L & Am_D & Am_O & _ & _).
    pose proof (bx_d_fN v C) as DfN0. pose proof (bx_d_fC v C) as DfC0. pose proof (bx_d_NC v C) as DNC0.
    pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZC v C) as DZC. pose proof (bx_d_ZW v C) as DZW.
    pose proof (bx_d_SC v C) as DSC. pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_CW v C) as DCW.
    pose proof (bx_d_IZ v C) as DIZ. pose proof (bx_d_IS v C) as DIS. pose proof (bx_d_IC v C) as DIC.
    pose proof (bx_d_IW v C) as DIW. pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_NS v C) as DNS.
    pose proof (bx_d_NC' v C) as DNCp. pose proof (bx_d_NW v C) as DNW.
    pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_C v C) as OC. pose proof (bx_o_S v C) as OS. pose proof (bx_o_W v C) as OW.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : AddrAU.img_hi = (addr! AddrAU.img_hi)) by reflexivity.
    assert (EG : A_SHGOT = (addr! A_SHGOT)) by reflexivity. assert (EV : A_SHVAR = (addr! A_SHVAR)) by reflexivity.
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    rewrite CSPe in *.
    change (hid (0 < NN -> 0 < NIN)) in NI4.
    hide_disj.
    (* the call's ranges against the frame [FA, sp) and `next`'s frame, as intervals *)
    assert (DfZ : ZP + 112 <= FA \/ sp <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); lia))). lia. }
    assert (DfS : S + 7176 <= FA \/ sp <= S).
    { pose proof (iv_apart S 7176 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sS v C x Hx))); lia))). lia. }
    assert (DfC : CP + 48 <= FA \/ sp <= CP).
    { pose proof (iv_apart CP 48 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sC v C x Hx))); lia))). lia. }
    assert (DfW : W + WN <= FA \/ sp <= W).
    { pose proof (iv_apart W WN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sW v C x Hx))); lia))). lia. }
    assert (DfI : INN = 0 \/ INP + INN <= FA \/ sp <= INP).
    { destruct (Z.eq_dec INN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart INP INN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sI v C x Hx))); lia))). lia. }
    assert (DfNI : NN = 0 \/ NIN + NN <= FA \/ sp <= NIN).
    { destruct (Z.eq_dec NN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart NIN NN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sN v C x Hx))); lia))). lia. }
    assert (DNZ' : ZP + 112 <= NF \/ NF + 64 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNS' : S + 7176 <= NF \/ NF + 64 <= S).
    { pose proof (iv_apart S 7176 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sS v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNC' : CP + 48 <= NF \/ NF + 64 <= CP).
    { pose proof (iv_apart CP 48 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sC v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNW' : W + WN <= NF \/ NF + 64 <= W).
    { pose proof (iv_apart W WN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sW v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNI' : INN = 0 \/ INP + INN <= NF \/ NF + 64 <= INP).
    { destruct (Z.eq_dec INN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart INP INN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sI v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNN' : NN = 0 \/ NIN + NN <= NF \/ NF + 64 <= NIN).
    { destruct (Z.eq_dec NN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart NIN NN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sN v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    hide_disj.
    (* the client ranges against `next`'s shadow bytes: client memory is outside the shadow region *)
    set (shN := shadow_of NF) in *.
    assert (ShNb : 2147450880 <= shN /\ shN + 8 <= 17594333495296).
    { unfold shN, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. clear - CNF1 CNF2 Ei. Z.div_mod_to_equations. lia. }
    assert (AmF : amem_rng FA 504) by (apply (amem_sub FA (sp - FA)); [exact Am_F0 | lia | lia | lia]).
    assert (AmN40 : amem_rng NF 40) by (apply (amem_sub NF 64); [exact Am_N | lia | lia | lia]).
    assert (AmZ48 : amem_rng (ZP + 48) 8) by (apply (amem_sub ZP 112); [exact Am_Z | lia | lia | lia]).
    assert (AmS8 : amem_rng (S + 8) 8) by (apply (amem_sub S 7176); [exact Am_S | lia | lia | lia]).
    assert (AmS64 : amem_rng (S + 76) 4) by (apply (amem_sub S 7176); [exact Am_S | lia | lia | lia]).
    (* a shadow fact's bytes miss all six ranges *)
    assert (DJS : forall P len, 0 < len -> amem_rng P len -> (P + len <= NF \/ NF + 64 <= P) ->
              disj_franges ib_ent6 (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len Hl HP HD. unfold ib_ent6.
      assert (HP0 : 0 <= P) by (unfold amem_rng, SHB, HIGHMEM_LO in HP; lia).
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmF HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmN40 HP Hl)|].
      apply disj_cons; [exact (sh_nf_apart NF P len CNF3 HP0 Hl ltac:(lia) HD)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmZ48 HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmS8 HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmS64 HP Hl)|].
      apply disj_nil. }
    (* the client ranges' layouts, unfolded and hidden, for the client cells against shN *)
    assert (AmZ' : (0 <= ZP /\ ZP + 112 <= 2147450880) \/ (17594333495296 <= ZP /\ ZP + 112 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; exact Am_Z).
    assert (AmS' : (0 <= S /\ S + 7176 <= 2147450880) \/ (17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_S; exact Am_S).
    assert (AmC' : (0 <= CP /\ CP + 48 <= 2147450880) \/ (17594333495296 <= CP /\ CP + 48 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_P; exact Am_P).
    assert (AmW' : (0 <= W /\ W + WN <= 2147450880) \/ (17594333495296 <= W /\ W + WN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_W; exact Am_W).
    assert (AmI' : (0 <= INP /\ INP + INN <= 2147450880) \/ (17594333495296 <= INP /\ INP + INN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_I; exact Am_I).
    assert (AmNI' : (0 <= NIN /\ NIN + NN <= 2147450880) \/ (17594333495296 <= NIN /\ NIN + NN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_NI; exact Am_NI).
    assert (AmF' : 17594333495296 <= FA - 16384).
    { pose proof (bx_CShi v C) as CShi. rewrite CSPe in CShi. unfold IB_CSTK, HIGHMEM_LO in CShi. lia. }
    assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    hide_disj.
    (* the entry's walks *)
    destruct (ib_entry_b v C RNG FP Mm R NIN NN W (is_wsize ist) H2 H8 H9 H10 H18 H23
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ShZ ShS CZS CZN CZA CWP CWS C352 C360 C448 C456
                MF MN MSN MZ MS)
      as (R' & M' & MS1 & R'2 & R'8 & R'9 & R'23 & R'17 & R'28 & R'25 & R'21 & R'24 & R'1 & R'3 & R'4
          & FS & C376 & C328 & CSHN & CNX & CS8 & CS12 & CS64 & CZ48 & AG & GR).
    fold shN in AG.
    exists R', M'. split; [exact MS1|].
    assert (Ehave : (if NIN =? 0 then 0 else NN) = (if in_null then 0 else zlength bytes)).
    { destruct in_null.
      - rewrite (proj1 HN eq_refl). reflexivity.
      - destruct (Z.eqb_spec NIN 0) as [E|E]; [| exact HNN].
        apply (proj2 HN) in E. discriminate E. }
    rewrite Ehave in R'24.
    assert (GRm : forall a n, mapped Mm a n -> mapped M' a n) by (intros a n Hm x Hx; apply GR, Hm, Hx).
    assert (WM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono s6a_segs Mm M')
      by exact (ShadowKitA.wmono_grow _ Mm M' GR).
    split.
    { unfold ib_start. cbv zeta.
      constructor; cbn [b_w b_i b_o w_s w_c w_r is_mode is_last is_wsize is_whave is_window is_lens is_work is_codes
                        is_wnext is_sane ir_next ir_have ir_put ic_input ic_msg iset_whave iset_last iset_mode
                        iset_window]; try rewrite CSPe.
      - (* bm_rod *)
        intros x Hx. rewrite (AG x); [exact (Mrod x Hx)|]. unfold RODA_LO, RODA_HI in *.
        cbn [in_franges]. assert (E1 : AddrAU.seg1_hi <= AddrAU.img_hi) by (vm_compute; congruence). lia.
      - exact CS8.
      - exact CS12.
      - ctr AG CWS.
      - exact CS64.
      - ctr AG CWP.
      - cstr AG CWin.
      - intros j Hj. cbv beta. replace (NIN + 0 + 1 * j) with (NIN + 1 * j) by lia. replace (0 + j) with j by lia.
        assert (Hj' : 0 <= j < NN).
        { destruct in_null; [cbn in Hj; lia | rewrite HNN; exact Hj]. }
        assert (NN0 : 0 < NN) by lia.
        eapply cell_agree_out; [exact AG | disjL | lia | lia | exact (CIn j Hj')].
      - replace (NIN + 0) with NIN by lia. exact CNX.
      - (* bm_put: put = 0, the window in frame 328 *)
        replace (W + 0) with W by lia. exact C328.
      - split; [destruct in_null; [lia | apply zlength_nonneg]|].
        destruct in_null; [left; reflexivity|]. right; left. rewrite <- HNN. lia.
      - split; [ctr AG CI0|]. split; [ctr AG CI8|]. split; [ctr AG CI12|]. split; [ctr AG CT|].
        split; [ctr AG CCa|]. split; [ctr AG CSt|]. ctr AG CH.
      - intros Hf. split; [symmetry; exact HINN|].
        destruct (Z.eq_dec INN 0) as [E0|E0].
        + intros i Hi. lia.
        + assert (II0 : 0 < INN) by lia. cstr AG (CINP Hf).
      - split; [exists 0; exact CZ48| ctr AG CZS].
      - intros E. exfalso. unfold TYPE, LEN in E. lia.
      - (* bm_fr: the save area past the writes, the slots from the walk *)
        split; [| exact FS].
        intros r o Hro. pose proof (SV r o Hro) as X. unfold IB_SAVE.
        assert (Ho : 504 <= o <= 600).
        { clear - Hro. unfold ib_saved in Hro. cbn [In] in Hro.
          repeat (destruct Hro as [Hro | Hro]; [inversion Hro; lia |]). destruct Hro. }
        eapply cell_agree_out; [exact AG | disjL | lia | lia | exact X].
      - (* bm_sh *)
        split; [ctr AG SG|]. split; [ctr AG SVr|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_S | unfold hid in DNS'; exact DNS'] | exact ShS]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_Z | unfold hid in DNZ'; exact DNZ'] | exact ShZ]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_P | unfold hid in DNC'; exact DNC'] | exact ShC]|].
        split.
        { eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_W | unfold hid in DNW'; exact DNW'] | exact ShW]. }
        split.
        { intros II0. eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_I |] | exact (ShI II0)].
          unfold hid in DNI'. lia. }
        split.
        { intros NN0. eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_NI |] | exact (ShN NN0)].
          unfold hid in DNN'. lia. }
        assert (BLF : 0 <= IB_LENFIX /\ IB_LENFIX + 2048 <= AddrAU.img_hi) by (split; vm_compute; congruence).
        assert (BDF : 0 <= IB_DISTFIX /\ IB_DISTFIX + 128 <= AddrAU.img_hi) by (split; vm_compute; congruence).
        assert (BOR : 0 <= IB_ORDER /\ IB_ORDER + 38 <= AddrAU.img_hi) by (split; vm_compute; congruence).
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_L | lia] | exact ShL]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_D | lia] | exact ShD]|].
        split; [eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_O | lia] | exact ShO]|].
        split; [exact CSHN|].
        unfold StackA.stk_shz0 in *. unfold IB_CSTK. rewrite CSPe.
        eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_C |] | exact ShK].
        unfold hid in DNC0. lia.
      - exact (GRm _ _ MF).
      - exact (GRm _ _ MN).
      - exact (GRm _ _ MZ).
      - exact (GRm _ _ MS).
      - exact (GRm _ _ MW).
      - exact (GRm _ _ MC).
      - exact (GRm _ _ MCs).
      - (* bm_arrs *)
        unfold ibarrs. cbn [w_s is_lens is_work is_codes is_wnext is_sane iset_whave iset_last iset_mode iset_window].
        destruct AR as (AR1 & AR2 & AR3).
        split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        split; [cstr AG CL|]. split; [cstr AG CWk|]. split; [cstr AG CC|].
        split; [exact AR1|]. split; [exact AR2|]. split; [exact AR3|].
        split; [ctr AG CWN|]. ctr AG CSN.
      - (* bm_rt *)
        apply (IbRt6a.rt_cellsA_agree _ Mm M' AG); [| exact RT].
        intros x Hx Hin. cbn [in_franges] in Hin. lia.
      - (* bm_inv *)
        apply (IbRt6a.mem_inv_agree _ Mm M' AG); [| exact MI].
        intros x Hx. cbn [in_franges] in Hx.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]].
        + apply MF. lia.
        + apply MN. lia.
        + apply MSN. lia.
        + apply MZ. lia.
        + apply MS. lia.
        + apply MS. lia.
      - (* bm_awin *)
        assert (AWT : forall P n, Callee6a.asan_win Mm P n -> Callee6a.asan_win M' P n).
        { intros P n (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw). split; [exact Ha|]. split; [exact Hn|].
          exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
          unfold ShadowWrA.shw in *. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport _ _ _ _ _ Hw WM). }
        split; [exact (AWT _ _ AWW)|]. split; [intros II0; exact (AWT _ _ (AWI II0)) | intros NN0; exact (AWT _ _ (AWN NN0))]. }
    split.
    { unfold IBHEAD, IBFIX. rewrite CSPe. rewrite H3 in R'3. rewrite H4 in R'4.
      split; [| split; [exact R'17 | exact R'28]].
      split; [exact R'2|]. split; [exact R'8|]. split; [exact R'9|]. split; [exact R'23|].
      split; [exact R'3 | exact R'4]. }
    split.
    { unfold IBVARS, ib_start. cbv zeta. cbn [b_w w_r ir_hold ir_bits ir_have].
      split; [exact R'25|]. split; [exact R'21 | exact R'24]. }
    split.
    { unfold ib_start. cbv zeta. cbn [b_w w_r ir_left w_s is_wsize iset_whave iset_last iset_mode iset_window].
      exact C376. }
    split; [exact R'1|]. split; [exact AG | exact GR].
  Qed.
End EntA.
End FXG.
