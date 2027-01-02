(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_alda.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                             (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW lines decided by hand: REVIEW-HEX 0x10007fff8000 / 0x7fff8000 / 0x7fffffffffff: ASan shadow-layout constants (the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-OFFSIZE AddrAU.d_stdout + 0x120 (3 lines) is the .got cell holding &__interception::real_memset: respelled as AU ARep's (addr! (AddrAU.sec_got_lo + 0x80)), the same address on both pins (d_stdout lies 0xa0 below .got on DUA and AU), so the same numeral term (                     ); REVIEW-DEC 65536 / 1048576 are values (65536 also the image floor,         on AU as on DUA), unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 45075715701dc79fb5457dc5cbec2f1c *)
(* mmap-port (the reuse walks,          ;            the body first): W8, LargeMmapAllocator::Deallocate on a
   secondary chunk, against ARecycleS r6's lda_stmtA (r6d's with (g), (h) S = AINSTANCE + 688, (i) RSEC cs RNG,
   (j) the chunk-bytes clause deleted from the continuation, (k) arelro m, (p) the continuation also gets the
   thread's stats array, which the walk holds at its end); with UnmapOrDie and
   ReleaseMemoryPagesToOS as Section hypotheses (ASysUnmapS r3's unm_stmtA, rel_stmtA). The madvise node goes through
   aev_tree, so the walk does not name AsanEmbed's decoder. Deallocate takes the spin lock, swap-removes the chunk
   from the array (n_chunks - 1, chunks_sorted_ := 0, the moved chunk's index word), counts the free, drops the lock,
   then the unmap callback: PoisonShadow(map_beg, map_size, 0), FlushUnneededASanShadowMemory (MemToShadow twice, then
   ReleaseMemoryPagesToOS), the thread's munmap counters, and the tail call UnmapOrDie. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout AHeapP ASec ASecFacts ASysUnmapS F_aqcrs RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS F_aensure F_aalloc3 F_apoison0 F_ammap AFpKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*                addr! for the image top (as ARefillP) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*               (   , as ARefillP): shad_div, which 11-15 took from ARepFrame *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac norm_addr H := match type of H with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in H end.
(* F_adealloc's array-word load and store (as in F_aqcrs) *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; cbn [length]; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; cbn [length]; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.
Local Ltac trc M WMx H solver :=
  let mc := lazymatch type of M with munch _ _ ?x => x end in
  let A := lazymatch type of H with rw_cells _ _ ?a _ => a end in
  let cs := lazymatch type of H with rw_cells _ _ _ ?c => c end in
  let H' := fresh H in
  assert (H' : rw_cells asegs mc A cs) by (eapply cells_frame; [exact H| exact M| exact WMx| solver]);
  clear H; rename H' into H.
(* the same when the step leaves the address as Z_to_bv 64 _ rather than wa _ *)
Local Ltac astoreZ ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; cbn [length]; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (Z_to_bv 64 ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; cbn [length]; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

(*               (r2 port): a closed cell / junk address in numeral form (stepper lookups match numerals) *)
Local Ltac numaddr H :=
  lazymatch type of H with
  | rw_cells ?s ?mm ?A ?c => let v := eval vm_compute in A in change A with v in H
  | junk_at ?mm ?A ?n => let v := eval vm_compute in A in change A with v in H
  end.

(*               (   , proof only): the next block is          's, copied unchanged from its F_aqcr handback          *)
(*           (helper for              's ENGINE rows, its OK                                              ; proof only):
   post_call composes every caller munch fact through the callee's footprint by `sub_fp W Wq`, which Lib/Tac proves by
   `unfold sub_fp; cbn [outside]; intros; slia`: lia over the negated ranges of a free x, 11.0 s u at PoisonShadow's call
   (the other seven transports there: 0.02 s each; slia-trace       src/seg/PrbAqcr3.v). The same fact follows from one
   range inclusion per callee interval, with no x and no negation: sub_fp_of_inside. *)
Lemma sub_fp_of_inside : forall (W W' : list ivl),
  Forall (fun iv => inside W' (fst iv) (snd iv - fst iv)) W -> sub_fp W W'.
Proof.
  intros W W' H x Hx. induction H as [|[lo hi] W Hin _ IH]; cbn; [exact I|].
  split; [| exact IH]. intros Hr. cbn [fst snd] in Hin.
  exact (inside_not_outside W' lo (hi - lo) x Hin ltac:(lia) Hx).
Qed.
(** one interval inside one of the caller's: pick the interval, then two linear lias *)
Local Ltac inside_pick := lazymatch goal with |- _ \/ _ => first [ left; split; lia | right; inside_pick ] end.
(** Lib/Tac's transport_after_call_cc, word for word but for its munch branch: sub_fp_of_inside first, the original
    `intros; slia` as the fallback *)
Local Ltac transport_after_call_cc segs m m' MU WM CC X B ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                  [ first [ apply sub_fp_of_inside;
                            repeat (apply Forall_cons; [cbn [fst snd inside]; inside_pick |]); apply Forall_nil
                          | unfold sub_fp; cbn [outside]; intros; slia ]
                  | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

(*               (   , proof only): Lib/Step's slia (first [exact I | lia | split; [lia|exact I]]) with one alternative in
   front: a goal "inside one of the munch windows" (a disjunction of range conjunctions, as Lib/Tac's store transport asks
   after astoreZ: 0.9 s and 1.85 s of whole-context lia, which case-splits over every disjunct; slia trace       p14) is
   proved by picking, BY SYNTAX ONLY, the window whose lower bound is the address's own base (X <= X + _ /\ _), then two lias;
   a goal without that shape fails the match at once (no lia tried: adr30's lia-per-disjunct picker made every failing pick
   pay a whole-context lia and slowed the file 65.6 -> 87.7 s u) and falls back to the old alternatives. *)
Local Ltac pick_base := lazymatch goal with
  | |- (?X <= ?X + _ /\ _) \/ _ => left; split; [lia | lia]
  | |- _ \/ ?R => right; pick_base
  end.
Local Ltac slia ::= first [ exact I | pick_base | lia | split; [lia|exact I] ].
(*               (   , proof only):          's inside_pick (block above, kept verbatim) tries `left; split; lia` on each caller
   window in turn, a failing whole-context lia per wrong window: 2.5 of the PoisonShadow call's 4.4 s (Ltac profile adp33).
   First the window whose lower bound is the callee interval's own base, BY SYNTAX (X <= X /\ _, X <= X + _ /\ _), then the
   original order. *)
Local Ltac inside_pick_syn := lazymatch goal with
  | |- (?X <= ?X /\ _) \/ _ => left; split; [lia | lia]
  | |- (?X <= ?X + _ /\ _) \/ _ => left; split; [lia | lia]
  | |- _ \/ ?R => right; inside_pick_syn
  end.
Local Ltac inside_pick ::= first [ inside_pick_syn
                                 | lazymatch goal with |- _ \/ _ => first [ left; split; lia | right; inside_pick ] end ].

Section CANSEC1. Context {rc : runConstT}.

(** a secondary header's four words in two halves *)
Lemma hdr_split : forall m A a b c d, rw_cells asegs m A [C8 a; C8 b; C8 c; C8 d] ->
  rw_cells asegs m A [C8 a; C8 b] /\ rw_cells asegs m (A + 16) [C8 c; C8 d].
Proof. intros m A a b c d H. apply (rw_cells_app _ _ A [C8 a; C8 b] [C8 c; C8 d]) in H. exact H. Qed.
Lemma hdr_join : forall m A a b c d, rw_cells asegs m A [C8 a; C8 b] -> rw_cells asegs m (A + 16) [C8 c; C8 d] ->
  rw_cells asegs m A [C8 a; C8 b; C8 c; C8 d].
Proof. intros m A a b c d H1 H2. apply (rw_cells_app _ _ A [C8 a; C8 b] [C8 c; C8 d]). split; [exact H1| exact H2]. Qed.

(** one word as a one-word array (for the array store helper) and back *)
Lemma u64arr_of_C8 : forall m A w, rw_cells asegs m A [C8 w] -> u64arr asegs m A [w].
Proof. intros m A w [[_ B] W]. split; [exact B| exact W]. Qed.
Lemma C8_of_u64arr : forall m A w, u64arr asegs m A [w] -> rw_cells asegs m A [C8 w].
Proof. intros m A w [B W]. split; [split; [cbn; tauto| exact B]| exact W]. Qed.

(** MemToShadow(p), a leaf, for p in low or high application memory: (p >> 3) + the shadow offset, the bounds read
    through the GOT words and poison_cells' globals; memory unchanged *)
Lemma mts_spec : forall RNG (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem) (p : Z),
  (0 <= p <= KLS \/ 0x10007fff8000 <= p <= 0x7fffffffffff) ->
  rw_cells asegs m GOT_CFLAGS [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address);
                            C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)] ->
  rw_cells asegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] ->
  rw_cells asegs m AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG ->
  (forall a1' a2' a3' a4' a5' a6' a7' t0',
     Q (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (Z_to_bv 64 (shad p)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f_asan_linux___ZN6__asanL11MemToShadowEm) fc None m (seg_rom asegs)).
Proof.
  intros until p. intros RP GOT SOFF HME RIMG KONT.
  unfold KLS in RP.
  unfold GOT_CFLAGS in GOT.   (*               RETARGET: the GOT block by ABase's name; the walk reads literal cells *)
  step. step.                                  (* auipc a1; ld a1,1232(a1): the shadow offset's address *)
  step.                                        (* ld a1,0(a1) *)
  step. step. step. step.                      (* add a2,a1,-1; sltu a3,a1,a2; add a3,a3,-1; and a3,a3,a2 *)
  step. if_cases K0; zify_cond K0.             (* bgeu a3,a0: low memory *)
  - step. step.                                (* srl a0,a0,3; add a0,a1,a0 *)
    setreg 10 (Z_to_bv 64 (shad p)) ltac:(unfold shad, ASHOFF; rewrite unsigned_lit by lia; reflexivity).
    step.                                      (* ret *)
    apply evtF_done.
    lazymatch goal with |- Q (MS _ _ (ret_pc (Z_to_bv 64 ?v)) _ _ _ _) => idtac | _ => idtac end.
    apply KONT.
  - (* high memory: past the (empty) middle range, inside [kHighMemBeg, kHighMemEnd] *)
    replace (Z.land _ 2147450879) with 2147450879 in K0 by (vm_compute; reflexivity).
    step. step. step. step.                    (* auipc a3; ld a3; auipc a4; ld a4: the middle range's ends *)
    step. step.                                (* ld a6,0(a3); ld a3,0(a4) *)
    step.                                      (* add a5,a6,-1 *)
    step. if_cases K1; zify_cond K1; [| exfalso; lia].        (* bgeu a5,a0 *)
    step. step.                                (* auipc a4; ld a4: kHighMemEnd's address *)
    step.                                      (* ld t0,0(a4) *)
    step. step.                                (* srl a4,t0,3; add a7,a4,a1 *)
    step. if_cases K2; zify_cond K2; [exfalso; lia|].         (* bltu t0,a0 *)
    step. if_cases K3; zify_cond K3; [exfalso; lia|].         (* bgeu a7,a0 *)
    step. step.                                (* srl a0,a0,3; add a0,a1,a0 *)
    setreg 10 (Z_to_bv 64 (shad p)) ltac:(unfold shad, ASHOFF; rewrite unsigned_lit by lia; reflexivity).
    step.                                      (* ret *)
    apply evtF_done. apply KONT.
Qed.

(** zero cells outside the image as azero, and azero on a sub-range *)
Lemma azero_of_cb : forall m A k, AddrAU.img_hi <= A -> 0 <= k -> A + k <= 2^64 ->
  rw_cells asegs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] -> azero m A k.
Proof.
  intros m A k HA K0 HK [[_ B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r, Z2Nat.id in W by lia.
  split; [| exact W].
  intros i Hi. destruct B as (_ & _ & B).
  specialize (B (Z.to_nat i) ltac:(rewrite repeat_length; lia)).
  rewrite Z2Nat.id in B by lia.
  rewrite (mrd_no_image asegs m A (A + k) (A + i) (no_image_asan _ _ HA) ltac:(lia) ltac:(lia) ltac:(lia)) in B.
  rewrite B. apply nth_error_repeat. lia.
Qed.
Lemma azero_sub : forall m A n A' n', azero m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> azero m A' n'.
Proof.
  intros m A n A' n' [Z0 (W0 & W1 & W)] H1 H2 H3. split.
  - intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply Z0. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
Qed.

(** the model's shadow release, embedded, in rel_stmtA's form (shad p = SHADOW_OFF + p >> 3); the madvise node through
    aev_tree, so the decoder is AsanEmbed's, whichever it is *)
Lemma aembed_release : forall atop {R} p size (X : AM R),
  aembed atop (release_shadow p size X) =
  (if rup (shad p) PG <? AsanCtrl.rdn (shad (p + size)) PG
   then ebind (aev_tree atop (AMadvise (rup (shad p) PG) (AsanCtrl.rdn (shad (p + size)) PG - rup (shad p) PG)
                                       MADV_DONTNEED))
              (fun _ => aembed atop X)
   else aembed atop X).
Proof.
  intros. unfold release_shadow, shad.
  replace (Z.shiftr p 3 + SHADOW_OFF) with (ASHOFF + Z.shiftr p 3) by (unfold SHADOW_OFF, ASHOFF; lia).
  replace (Z.shiftr (p + size) 3 + SHADOW_OFF) with (ASHOFF + Z.shiftr (p + size) 3) by (unfold SHADOW_OFF, ASHOFF; lia).
  destruct (_ <? _); reflexivity.
Qed.

(** frames with no wmono: what is framed lies outside W, where munch keeps the memory (so the read and the writable
    views) as it was. UnmapOrDie's post has no wmono: the unmapped range loses its view *)
Lemma wr_at_munch : forall W m m' A n, wr_at asegs m A n -> munch W m m' -> disjoint_from W A n -> wr_at asegs m' A n.
Proof.
  intros W m m' A n (Ha & Hn & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hm; [apply H; exact Hi|].
  eapply disjoint_outside; [exact Hd|]. rewrite wa_unsigned by lia. lia.
Qed.
Lemma rw_cells_munch : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb| exact Hm|]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_munch; [exact Hw| exact Hm| exact Hd].
Qed.
Lemma junk_munch : forall W m m' A n, junk_at m A n -> munch W m m' -> 0 <= n -> disjoint_from W A n -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] Hm Hn Hd. exists bs. eapply rw_cells_munch; [exact H| exact Hm|].
  cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact Hd.
Qed.
Lemma fill_munch : forall W m m' A n v, fill_at m A n v -> munch W m m' -> 0 <= n -> disjoint_from W A n -> fill_at m' A n v.
Proof.
  intros W m m' A n v H Hm Hn Hd. unfold fill_at in *. eapply rw_cells_munch; [exact H| exact Hm|].
  cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact Hd.
Qed.
Lemma u64arr_munch : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. split.
  - eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u64s_length. rewrite Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_munch; [exact Wr| exact Hm| exact Hd].
Qed.
Lemma azero_munch : forall W m m' A n, azero m A n -> munch W m m' -> 0 <= A -> A + n <= 2^64 ->
  disjoint_from W A n -> azero m' A n.
Proof.
  intros W m m' A n [Z0 Wr] Hm HA HB Hd. split.
  - intros i Hi. rewrite Hm; [apply Z0; exact Hi|]. eapply disjoint_outside; [exact Hd|]. rewrite wa_unsigned by lia. lia.
  - eapply wr_at_munch; [exact Wr| exact Hm| exact Hd].
Qed.

Lemma arelro_munch : forall W m m', arelro m -> munch W m m' -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) ->
  arelro m'.
Proof.
  intros W m m' R MU D i Hi. rewrite <- (R i Hi). apply MU. unfold ARELRO_LO, ARELRO_HI in *.
  rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.

(* an image-side cell across UnmapOrDie (its footprint: the frame and the chunk, both apart from the image) *)
Local Ltac fr6 MU H :=
  eapply rw_cells_munch; [exact H| exact MU| cbn [disjoint_from cells_size csize Nat.add];
    try unfold AINSTANCE; try unfold ATP88; try unfold ATSD; lia].

Lemma junk_of_u64arr' : forall m A ws, u64arr asegs m A ws -> junk_at m A (8 * Z.of_nat (length ws)).
Proof.
  intros m A ws [B W]. exists (u64s ws). split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite u64s_length; lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact W.
Qed.

(** the swap-remove on a list: the last entry takes position i, the list loses its last entry *)
Lemma upd_same : forall {X} (l : list X) i v, nth_error l i = Some v -> upd l i v = l.
Proof.
  induction l as [|a l IH]; intros [|i] v H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - f_equal. apply IH. exact H.
Qed.
Lemma firstn_upd : forall {X} (l : list X) k i v, (i < k)%nat -> firstn k (upd l i v) = upd (firstn k l) i v.
Proof.
  induction l as [|a l IH]; intros k i v Hik; [destruct k; reflexivity|].
  destruct k as [|k]; [lia|]. destruct i as [|i]; cbn; [reflexivity|]. f_equal. apply IH. lia.
Qed.
Lemma upd_app_len : forall {X} (a b : list X) x v, upd (a ++ x :: b) (length a) v = a ++ v :: b.
Proof. induction a as [|y a IH]; intros b x v; cbn; [reflexivity| f_equal; apply IH]. Qed.
Lemma map_upd : forall {X Y} (f : X -> Y) l i v, map f (upd l i v) = upd (map f l) i (f v).
Proof. induction l as [|a l IH]; intros [|i] v; cbn; try reflexivity; f_equal; apply IH. Qed.
Lemma nth_split_at' : forall {X} (l : list X) k d, (k < length l)%nat -> l = firstn k l ++ nth k l d :: skipn (S k) l.
Proof. induction l as [|x l IH]; intros [|k] d H; cbn in *; try lia; [reflexivity|]. f_equal. apply IH. lia. Qed.
Lemma nth_error_firstn_lt : forall {X} (l : list X) k j, (j < k)%nat -> nth_error (firstn k l) j = nth_error l j.
Proof.
  induction l as [|a l IH]; intros k j H; [destruct k; reflexivity|].
  destruct k as [|k]; [lia|]. destruct j as [|j]; cbn; [reflexivity|]. apply IH. lia.
Qed.
Lemma map_firstn' : forall {X Y} (f : X -> Y) n l, map f (firstn n l) = firstn n (map f l).
Proof. intros X Y f n. induction n as [|n IH]; intros [|a l]; cbn; try reflexivity. f_equal. apply IH. Qed.
Lemma last_split : forall {X} (l : list X) y, nth_error l (pred (length l)) = Some y ->
  l = firstn (pred (length l)) l ++ [y].
Proof.
  intros X l y H. assert (HL : (pred (length l) < length l)%nat) by (apply nth_error_Some; rewrite H; discriminate).
  rewrite (nth_split_at' l (pred (length l)) y HL) at 1. rewrite (nth_error_nth l _ y H).
  rewrite skipn_all2 by lia. reflexivity.
Qed.
Lemma swap_remove_perm : forall {X} (l : list X) i x y,
  nth_error l i = Some x -> nth_error l (pred (length l)) = Some y ->
  Permutation l (x :: firstn (pred (length l)) (upd l i y)).
Proof.
  intros X l i x y Hi Hy.
  assert (Hlt : (i < length l)%nat) by (apply nth_error_Some; rewrite Hi; discriminate).
  pose proof (last_split l y Hy) as SP.
  destruct (Nat.eq_dec i (pred (length l))) as [-> | NE].
  - rewrite Hy in Hi. injection Hi as <-. rewrite (upd_same l _ y Hy).
    rewrite SP at 1. apply Permutation_sym, Permutation_cons_append.
  - assert (Hi' : (i < pred (length l))%nat) by lia.
    rewrite firstn_upd by exact Hi'.
    set (l1 := firstn (pred (length l)) l) in *.
    assert (L1 : length l1 = pred (length l)) by (unfold l1; rewrite length_firstn; lia).
    assert (Hi1 : nth_error l1 i = Some x).
    { rewrite SP in Hi. rewrite nth_error_app1 in Hi by lia. exact Hi. }
    pose proof (nth_split_at' l1 i x ltac:(lia)) as SP1. rewrite (nth_error_nth l1 i x Hi1) in SP1.
    set (a := firstn i l1) in *. set (b := skipn (S i) l1) in *.
    assert (LA : length a = i) by (unfold a; rewrite length_firstn; lia).
    rewrite SP1. rewrite <- LA. rewrite upd_app_len.
    rewrite SP. rewrite SP1. rewrite <- app_assoc. cbn [app].
    eapply perm_trans; [apply Permutation_sym, Permutation_middle|].
    apply perm_skip. apply Permutation_app_head. apply Permutation_sym, Permutation_cons_append.
Qed.
(** a secondary chunk across a footprint that misses all of it but (at most) its header, whose new cells are given *)
Lemma asec_chunk_rehead : forall L W m m' mb ms n idx idx' lv,
  munch W m m' -> sec_wf1 L (CSec mb ms n) ->
  disjoint_from W (mb + 32) (ms - 32) -> disjoint_from W (shad mb) (ms / 8) ->
  rw_cells asegs m' mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 idx')] ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx' lv.
Proof.
  intros L W m m' mb ms n idx idx' lv MU WF1 DC DS HD CH. pose proof WF1 as WF0. cbn [sec_wf1] in WF0.
  destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [exact HD|].
  split; [eapply junk_munch; [exact H2| exact MU| clear -RSR NSE MSR G4 G5; lia| eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply rw_cells_munch; [exact H3| exact MU| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_munch; [exact H4| exact MU| clear -RSR NSE MSR G4 G5; lia| eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply rw_cells_munch; [exact H5| exact MU| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]. }
  split; [eapply junk_munch; [exact H6| exact MU| clear -RSR NSE MSR G4 G5; lia| eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply fill_munch; [exact S1| exact MU| lia| eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply rw_cells_munch; [exact S2| exact MU| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1 GRP; lia]|].
  eapply fill_munch; [exact S3| exact MU| lia| rewrite GR2; eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1; lia].
Qed.
Lemma asec_chunk_munch : forall L W m m' mb ms n idx lv,
  munch W m m' -> sec_wf1 L (CSec mb ms n) -> disjoint_from W mb ms -> disjoint_from W (shad mb) (ms / 8) ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros L W m m' mb ms n idx lv MU WF1 DC DS CH. pose proof WF1 as WF0. cbn [sec_wf1] in WF0.
  destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
  eapply asec_chunk_rehead; [exact MU| exact WF1| eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G5; lia
    | exact DS| | exact CH].
  pose proof CH as CH0. cbn [asec_chunk] in CH0. destruct CH0 as (H1 & _).
  eapply rw_cells_munch; [exact H1| exact MU| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G5; lia].
Qed.
Lemma u64arr_app : forall m A l1 l2,
  u64arr asegs m A (l1 ++ l2) <-> u64arr asegs m A l1 /\ u64arr asegs m (A + 8 * Z.of_nat (length l1)) l2.
Proof.
  intros m A l1 l2. unfold u64arr. rewrite u64s_app, bytes_at_app, u64s_length, length_app.
  replace (A + Z.of_nat (8 * length l1)) with (A + 8 * Z.of_nat (length l1)) by lia.
  split.
  - intros ((B1 & B2) & (W0 & W1 & W)). split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [destruct B2 as (B20 & _); lia|]. split; [lia|]. intros i Hi.
      replace (A + 8 * Z.of_nat (length l1) + i) with (A + (8 * Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros ((B1 & W1) & (B2 & W2)). split; [split; [exact B1| exact B2]|].
    destruct W1 as (P0 & P1 & P). destruct W2 as (Q0 & Q1 & Q). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (8 * Z.of_nat (length l1))); [apply P; lia|].
    replace (A + i) with (A + 8 * Z.of_nat (length l1) + (i - 8 * Z.of_nat (length l1))) by lia. apply Q. lia.
Qed.

(** W8's footprint (the frame, the allocator, the array's live words, the thread's stats, the moved entry's index
    words, the chunk and its shadow) against a range inside another well-formed chunk, and against that chunk's
    shadow *)
Definition W8L (L : alayout) (spz nsec lmb mb ms : Z) : list (Z * Z) :=
  [(spz - 2048, spz); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * nsec);
   (al_t L + 2800, al_t L + 3168); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)].
Lemma range_vs_W8L : forall L cb cms cn mb ms n spz lo nsec lmb A k,
  alayout_ok L -> sec_wf1 L (CSec cb cms cn) -> sec_wf1 L (CSec mb ms n) ->
  ATOP <= lo -> lo <= spz - 2048 -> 0 <= nsec <= 1048576 ->
  cb <= A -> A + k <= cb + cms -> 0 <= k ->
  (A + k <= mb \/ mb + ms <= A) -> (A + k <= lmb + 16 \/ lmb + 32 <= A) ->
  disjoint_from (W8L L spz nsec lmb mb ms) A k.
Proof.
  intros L cb cms cn mb ms n spz lo nsec lmb A k ALO WC WM CEIL LO NS HA HB HK DM DH.
  cbn [sec_wf1] in WC, WM. destruct WC as (C1 & C2 & C3 & C4 & C5 & C6 & C7). destruct C7 as (CT & _ & _ & CP & _).
  destruct WM as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  assert (SH1 : 2147450880 <= shad mb) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unfold ASHOFF; unfold ablk, AIMG_HI, KLS in G2; Z.div_mod_to_equations; lia).
  assert (SH2 : shad mb + shlen ms <= 17594333495296)
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; unfold ASHOFF; unfold ablk, AIMG_HI, KLS in G2; Z.div_mod_to_equations; lia).
  pose proof (ao_ptr _ ALO) as (_ & _ & PA3 & _ & _). pose proof (aobj_img _ _ (ao_ptr _ ALO) ltac:(lia)) as PIMG.
  unfold W8L, ablk, AIMG_HI, KLS in *. cbn [disjoint_from]. repeat split.
  all: first [ clear - C3 HB CEIL LO; lia | clear - C2 HA; lia | clear - CP HA HB PA3 NS; lia | clear - CT HA HB; lia
             | clear - DH; lia | clear - DM; lia | clear - C2 HA HB SH1 SH2; lia ].
Qed.
Lemma shadow_vs_W8L : forall L cb cms cn mb ms n spz lo nsec lmb lms ln,
  alayout_ok L -> sec_wf1 L (CSec cb cms cn) -> sec_wf1 L (CSec mb ms n) -> sec_wf1 L (CSec lmb lms ln) ->
  ATOP <= lo -> lo <= spz - 2048 -> 0 <= nsec <= 1048576 ->
  (cb + cms <= mb \/ mb + ms <= cb) ->
  disjoint_from (W8L L spz nsec lmb mb ms) (shad cb) (cms / 8).
Proof.
  intros L cb cms cn mb ms n spz lo nsec lmb lms ln ALO WC WM WL CEIL LO NS DM.
  cbn [sec_wf1] in WC, WM, WL. destruct WC as (C1 & C2 & C3 & C4 & C5 & C6 & _).
  destruct WM as (G1 & G2 & G3 & G4 & G5 & G6 & _). destruct WL as (L1 & L2 & L3 & L4 & L5 & L6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  pose proof (sec_facts cn ltac:(lia) C6) as (_ & _ & _ & CRSR & _ & CNSE & _ & CMSR & CMSM & _). rewrite <- C4 in CMSR, CMSM.
  pose proof (sec_facts ln ltac:(lia) L6) as (_ & _ & _ & LRSR & _ & LNSE & _ & LMSR & _). rewrite <- L4 in LMSR.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  pose proof (ao_ptr _ ALO) as (_ & _ & PA3 & PA4 & _). pose proof (ao_t _ ALO) as (_ & _ & TA3 & TA4 & _).
  unfold W8L, ablk, sclr, AIMG_HI, KLS in *. cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF.
  repeat split.
  all: first [ clear - C2 C3 CMSR CNSE CRSR C5 ATLO ATHI CEIL LO; Z.div_mod_to_equations; lia
             | clear - C2 CMSR CNSE CRSR C5; Z.div_mod_to_equations; lia
             | clear - C2 C3 CMSR CNSE CRSR C5 PA3 PA4 NS ATHI; Z.div_mod_to_equations; lia
             | clear - C2 C3 CMSR CNSE CRSR C5 TA3 TA4 ATHI; Z.div_mod_to_equations; lia
             | clear - C2 C3 CMSR CNSE CRSR C5 L2 L3 LMSR LNSE LRSR L5 ATHI; Z.div_mod_to_equations; lia
             | clear - C2 C3 CMSR CNSE CRSR C5 G2 G3 MSR NSE RSR G5 ATHI; Z.div_mod_to_equations; lia
             | clear - DM C1 G1 CMSM MSM CMSR CNSE CRSR C5 MSR NSE RSR G5; Z.div_mod_to_equations; lia ].
Qed.

Lemma outside_app : forall l1 l2 x, outside (l1 ++ l2) x -> outside l1 x /\ outside l2 x.
Proof.
  induction l1 as [|[lo hi] l1 IH]; intros l2 x H; cbn in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH l2 x H2) as [A B]. split; [split; assumption| exact B].
Qed.
Lemma outside_sec_hdr : forall l a b c x, In (CSec a b c) l -> outside (ARecycleS.sec_hdr_W l) x -> ~ (a <= x < a + 32).
Proof.
  induction l as [|ch l IH]; intros a b c x IN H; [destruct IN|].
  unfold ARecycleS.sec_hdr_W in H. cbn [flat_map] in H. apply outside_app in H. destruct H as [H1 H2].
  destruct IN as [-> | IN]; [cbn in H1; destruct H1 as [H1 _]; exact H1|].
  eapply IH; [exact IN| exact H2].
Qed.
Lemma sec_disjoint_tail : forall c l, sec_disjoint (c :: l) -> sec_disjoint l.
Proof.
  intros c l [ND PW]. split; [inversion ND; assumption|].
  intros ci cj Hi Hj NE. apply PW; [right; exact Hi| right; exact Hj| exact NE].
Qed.

(**           (ASysUnmapS r4 / ARecycleS r9): carry a footprint range across the release, which keeps what lies apart
    from the chunk's shadow; [tac] proves the range apart *)
Local Ltac keep1 FPW H tac :=
  let H' := fresh "K" in
  pose proof (AFpKeep.rng_fp_keep1 _ _ _ _ _ _ FPW H) as H';
  lazymatch type of H' with ?D -> _ => let X := fresh "D" in assert (X : D) by tac; specialize (H' X); clear X end;
  clear H; rename H' into H.

Section W8.
  Hypothesis UNM : unm_stmtA.
  Hypothesis REL : rel_stmtA.

  (**               (    (4), proof only): the part of lda_spec from cut point 3 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma lda_cut3 :
      forall (RNG : footprint),
      forall (R : Type),
      forall (k : astate → AM R),
      forall (Q : R → footprint → machine_state → Prop),
      forall (ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : amem),
      forall (L : alayout),
      forall (st : astate),
      forall (cs order : list achunk),
      forall (i : nat),
      forall (mb ms n lo : Z),
      forall (sj : list word),
      forall (CEIL : ATOP <= lo),
      forall (LO : lo <= bv_unsigned sp - 2048),
      forall (bsj : list byte),
      forall (m0 : amem),
      forall (lmb : Z),
      forall (m1 : amem),
      forall (s16 s24 : word),
      forall (m3 : amem),
      forall (ARL : arelro m),
      forall (NTH : nth_error order i = Some (CSec mb ms n)),
      forall (WFS : asec_wf L st cs),
      forall (ARC : ARecycleS.asec_arr_rc L st cs order i m),
      forall (INST : asec_inst L m),
      forall (PZ : aprim0 L m),
      forall (SHZ : ashz L cs m),
      forall (AINS : ainstance L st m),
      forall (SSEP : boxed (AddrAU.d__ZN6__asanL8instanceE + 688 + 32 <= mb ∨ mb + ms <= AddrAU.d__ZN6__asanL8instanceE + 688 + 16)),
      forall (M3 : F_aensure.m3_cells L m),
      forall (USJ : boxed (u64arr asegs m (al_t L + 2800) sj)),
      forall (LSJ : length sj = 46%nat),
      forall (RSC : RSEC cs RNG),
      forall (KONT : ∀ (st' : astate) (cs' : list achunk) (RNG' : footprint) (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' → st' = set_nsec (a_nsec st - 1) st → cs ≡ₚ CSec mb ms n :: cs' → asec_wf L st' cs' → asec_arr L st' cs' m' → asec_inst L m' → aprim0 L m' → ashz L cs' m' → munch (ARecycleS.lda_W L st order mb ms (AddrAU.d__ZN6__asanL8instanceE + 688) sp ARecycleS.LDA_STK) m m' → ainstance L st' m' → (∃ sj' : list word, u64arr asegs m' (al_t L + 2800) sj' ∧ length sj' = 46%nat) → F_aensure.m3_cells L m' → mem_inv asegs m' → stk asegs m' lo (bv_unsigned sp) → implS asegs RNG' (aembed ATOP (k st')) (epostF Q) (MS (mkR ra sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))),
      forall (ALO : alayout_ok L),
      forall (WP : a_ptr_array st = al_ptr_array L),
      forall (WR : a_nres st mod 16384 = 0 ∧ 0 <= a_nres st <= 1048576),
      forall (WL : Z.of_nat (length cs) = a_nsec st),
      forall (WB : 0 <= a_nsec st <= a_nres st),
      forall (WF1 : Forall (sec_wf1 L) cs),
      forall (WD : sec_disjoint cs),
      forall (PERM : order ≡ₚ cs),
      forall (JPA : junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))),
      forall (ACH : ∀ (j : nat) (ch : achunk), nth_error order j = Some ch → if (j =? i)%nat then ARecycleS.asec_chunk_rc m ch (Z.of_nat j) else ∃ lv : bool, (lv = true ↔ sec_live st ch) ∧ asec_chunk m ch (Z.of_nat j) lv),
      forall (INch : In (CSec mb ms n) cs),
      forall (WFc : sec_wf1 L (CSec mb ms n)),
      forall (HJ : junk_at m (mb + 32) (ms - 32)),
      forall (m4 m5 : amem),
      forall (HW : wr_at asegs m5 (shad mb) (shlen ms)),
      forall (I32 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (I48 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (I64 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)]),
      forall (I72 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x48)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (I984 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x3d8)) [C1 (Z_to_bv 8 0)]),
      forall (I40 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (I56 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (IP : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x50)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (srt : byte),
      forall (IJ1 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) 32),
      forall (IJ2 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) 512),
      forall (IJ3 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) 16),
      forall (G1 : mb mod 4096 = 0),
      forall (G2 : boxed (ablk mb (mb + ms))),
      forall (G3 : mb + ms <= ATOP),
      forall (G4 : ms = sec_map_size n),
      forall (G5 : 64512 < n <= AREQMAX),
      forall (G6 : is_primary n = false),
      forall (SCL : boxed (sec_clear L mb ms)),
      forall (RSE : rounded_size n = (n + 7) / 8 * 8),
      forall (RSR : n <= rounded_size n <= n + 7),
      forall (NSE : needed_size n = rounded_size n + 4096),
      forall (MSR : needed_size n + 4096 <= ms <= needed_size n + 8191),
      forall (MSM : ms mod 4096 = 0),
      forall (GM : (addr! AIMG_HI) <= mb),
      forall (LORD : Z.of_nat (length order) = a_nsec st),
      forall (NPOS : (i < length order)%nat),
      forall (TA1 : al_t L mod 4096 = 0),
      forall (TA2 : 4096 <= al_t L),
      forall (TA3 : al_t L + 4096 <= ATOP),
      forall (TA4 : boxed (sclr (al_t L) 4096)),
      forall (TA5 : boxed (iclr (al_t L) 4096)),
      forall (PIMG : (addr! AIMG_HI) <= al_ptr_array L),
      forall (PA1 : al_ptr_array L mod 4096 = 0),
      forall (PA2 : 4096 <= al_ptr_array L),
      forall (PA3 : al_ptr_array L + 8388608 <= ATOP),
      forall (PA4 : boxed (sclr (al_ptr_array L) 8388608)),
      forall (PA5 : boxed (iclr (al_ptr_array L) 8388608)),
      forall (LPLm : length (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) = length order),
      forall (lms ln : Z),
      forall (NLc : nth_error order (Init.Nat.pred (length order)) = Some (CSec lmb lms ln)),
      forall (INl : In (CSec lmb lms ln) cs),
      forall (WFl : sec_wf1 L (CSec lmb lms ln)),
      forall (L1 : lmb mod 4096 = 0),
      forall (L2 : boxed (ablk lmb (lmb + lms))),
      forall (L3 : lmb + lms <= ATOP),
      forall (L4 : lms = sec_map_size ln),
      forall (L5 : 64512 < ln <= AREQMAX),
      forall (L6 : is_primary ln = false),
      forall (LRSR : ln <= rounded_size ln <= ln + 7),
      forall (LNSE : needed_size ln = rounded_size ln + 4096),
      forall (LMS : needed_size ln + 4096 <= lms <= needed_size ln + 8191),
      forall (LGM : (addr! AIMG_HI) <= lmb),
      forall (LMR : 0 <= lmb + 24 < 2 ^ 64),
      forall (LST : boxed (lmb + lms <= al_t L ∨ al_t L + 4096 <= lmb)),
      forall (LSC : boxed (lmb + lms <= al_ctx L ∨ al_ctx L + 65536 <= lmb)),
      forall (LSP : boxed (lmb + lms <= al_ptr_array L ∨ al_ptr_array L + 8388608 <= lmb)),
      forall (DL : boxed (lmb = mb ∨ lmb + lms <= mb ∨ mb + ms <= lmb)),
      forall (EVL : nth (Z.to_nat (a_nsec st - 1)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 lmb),
      forall (lidx : Z),
      forall (SAL : length (words_of_bytes bsj) = 4%nat),
      forall (bsj2 : list byte),
      forall (SA2 : u64arr asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) (words_of_bytes bsj2)),
      forall (SA2L : length (words_of_bytes bsj2) = 64%nat),
      forall (P1 : rw_cells asegs m5 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (P2 : rw_cells asegs m5 (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)]),
      forall (P3 : rt_real_mem m5),
      forall (P4 : rw_cells asegs m5 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
      forall (P5 : rw_cells asegs m5 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
      forall (P6 : rw_cells asegs m5 AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]),
      forall (P7 : rw_cells asegs m5 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)) [C8 (Z_to_bv 64 18446744073709551615)]),
      forall (Q1 : rw_cells asegs m5 (addr! (AddrAU.d_stdout + 0xe0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)]),
      forall (Q2 : rw_cells asegs m5 AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]),
      forall (Q3 : rw_cells asegs m5 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (Q4 : rw_cells asegs m5 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)]),
      forall (Q5 : rw_cells asegs m5 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)]),
      forall (TIc : rw_cells asegs m5 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
      forall (TKc : rw_cells asegs m5 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
      forall (T88 : rw_cells asegs m5 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
      forall (TSD : rw_cells asegs m5 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]),
      forall (CTc : boxed (rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])),
      forall (M3a : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (M3b : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (M3c : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (M3d : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (CIMG : (addr! AIMG_HI) <= al_ctx L),
      forall (CA1 : al_ctx L mod 4096 = 0),
      forall (CA2 : 4096 <= al_ctx L),
      forall (CA3 : al_ctx L + 65536 <= ATOP),
      forall (CA4 : boxed (sclr (al_ctx L) 65536)),
      forall (CA5 : boxed (iclr (al_ctx L) 65536)),
      forall (SHL : (addr! AIMG_HI) <= shad mb),
      forall (SHL2 : 2147450880 <= shad mb),
      forall (SHN : 0 <= shlen ms),
      forall (SHB : shad mb + shlen ms <= 17594333495296),
      forall (sjunk : list byte),
      forall (SJL : length sjunk = Z.to_nat (shlen ms)),
      forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
      forall (junk : list byte),
      forall (FR : rw_cells asegs m5 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (K0 : Z.land 4095 (mb + 4096) = 0),
      forall (AMOL : amo_aligned AW (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8))) = true),
      forall (EV : nth (Z.to_nat (Z.of_nat i)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 mb),
      forall (K1 : mb = mb),
      forall (K2 : Z.of_nat i < a_nsec st),
      forall (I112 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 (a_nres st)); C8 (Z_to_bv 64 (a_nsec st + -1))]),
      forall (ISRT : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]),
      forall (SA : u64arr asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) (upd (upd (words_of_bytes bsj) (Z.to_nat 1) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 1) (words_of_bytes bsj) (Z_to_bv 64 0)) + 1))) (Z.to_nat 2) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 2) (words_of_bytes bsj) (Z_to_bv 64 0)) - bv_unsigned (Z_to_bv 64 ms))))),
      forall (AMOS1 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0))) = true),
      forall (AMOS2 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c8))) = true),
      forall (S16c : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [C8 (amo_val AMO_ADD s16 (Z_to_bv 64 (0 - bv_unsigned (Z_to_bv 64 ms)))); C8 (amo_val AMO_ADD s24 (Z_to_bv 64 (0 - bv_unsigned (Z_to_bv 64 ms))))]),
      forall (LK4 : rw_cells asegs m5 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)]),
      forall (PCm : F_apoison.poison_cells m3),
      forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : word),
      forall (PSZ : rw_cells asegs m5 (shad mb) [CB (Z.to_nat (shlen ms)) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen ms)))]),
      forall (H1a : rw_cells asegs m5 mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms)]),
      forall (LH16 : rw_cells asegs m5 (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln))]),
      forall (LH24 : rw_cells asegs m5 (lmb + 24) [C8 (Z_to_bv 64 (Z.of_nat i))]),
      forall (UPA : u64arr asegs m5 (al_ptr_array L) (upd (map (λ ch : achunk, Z_to_bv 64 (sec_mb ch)) order) (Z.to_nat (Z.of_nat i)) (Z_to_bv 64 lmb))),
      forall (RLO : 0 <= mb <= 2147446784 ∨ 17594333495296 <= mb <= 140737488355327),
      forall (RHI : 0 <= mb + ms <= 2147446784 ∨ 17594333495296 <= mb + ms <= 140737488355327),
      forall (junk0 : list byte),
      forall (b1' b2' b3' b4' b5' b6' b7' u0' c1' c2' c3' c4' c5' c6' c7' w0' : word),
      forall (SHE : shad (mb + ms) = shad mb + shlen ms),
      forall (AZS : azero m4 (shad mb) (shlen ms)),
      forall (RMC : F_ammap.rmap_cells m4),
      forall (ARR : arelro m4),
      forall (RNG1 : footprint),
      forall (d0 d1 d2 e0 e1 e2 e3 e4 e5 e6 e7 d3 d4 d5 d6 : word),
      forall (FP1 : AFpKeep.fp_keep [(rup (shad mb) PG, AsanCtrl.rdn (shad (mb + ms)) PG)] RNG RNG1),
      forall (MI : mem_inv asegs m5),
      forall (ST : stk asegs m5 lo (bv_unsigned sp + -32)),
      forall (FPW : AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG1),
      forall (RIMG : rng_aimg RNG1),
      forall (RSTK : rng RNG1 lo (bv_unsigned sp - lo)),
      forall (RMB : rng RNG1 mb ms),
      forall (RPA : rng RNG1 (al_ptr_array L) (8 * a_nres st)),
      forall (RS16 : rng RNG1 (AddrAU.d__ZN6__asanL8instanceE + 688 + 16) 16),
      forall (RTT : rng RNG1 (al_t L) 4096),
      forall (RCX : rng RNG1 (al_ctx L) 4096),
      forall (RLM : rng RNG1 lmb lms),
      forall (MU0 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (al_t L + 2800, al_t L + 3168); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m m5),
      forall (MU5 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m m5),
      forall (WM0 : wmono asegs m m5),
      evtF asegs RNG1 (λ ms' : machine_state, implS asegs RNG1 (aembed ATOP (ev (AMunmap mb ms) (λ r : Z, if r =? 0 then k (set_nsec (a_nsec st - 1) st) else if is_err r then aundef_ USpin (k (set_nsec (a_nsec st - 1) st)) else aundef_ UBadAnswer (k (set_nsec (a_nsec st - 1) st))))) (epostF Q) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv + 0x100))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp (Z_to_bv 64 ATP) d0 d1 d2 (Z_to_bv 64 mb) (Z_to_bv 64 mb) e0 e1 e2 e3 e4 e5 e6 e7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 d3 d4 d5 d6) F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv + 0x100))) fc None m5 (seg_rom asegs)).
  Proof.
    intros RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO bsj m0 lmb m1 s16 s24 m3 ARL NTH WFS ARC INST PZ SHZ AINS SSEP M3 USJ LSJ RSC KONT ALO WP WR WL WB WF1 WD PERM JPA ACH INch WFc HJ m4 m5 HW I32 I48 I64 I72 I984 I40 I56 IP srt IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR LST LSC LSP DL EVL lidx SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SPR junk FR K0 AMOL EV K1 K2 I112 ISRT SA AMOS1 AMOS2 S16c LK4 PCm x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 PSZ H1a LH16 LH24 UPA RLO RHI junk0 b1' b2' b3' b4' b5' b6' b7' u0' c1' c2' c3' c4' c5' c6' c7' w0' SHE AZS RMC ARR RNG1 d0 d1 d2 e0 e1 e2 e3 e4 e5 e6 e7 d3 d4 d5 d6 FP1 MI ST FPW RIMG RSTK RMB RPA RS16 RTT RCX RLM MU0 MU5 WM0.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    (* GetCurrentThreadStats, then thread_stats.munmaps++, munmaped += map_size (words 11 and 12) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (CTc' : rw_cells asegs mm (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])
        by (unbox CTc; eapply cells_frame; [exact CTc| exact MU5| exact WM0|]; cbn [disjoint_from cells_size csize Nat.add];
            unbox CA4; unbox LSC; unbox SCL; destruct SCL as (_ & SCC & _);
            pose proof (ad_ctx_ptr _ ALO) as ACPd; unfold adisj in ACPd; unfold sclr, KLS in *;
            clear - CA4 CA3 CIMG LSC SCC ACPd CEIL LO SHL2 SHB WR WB LMS LNSE LRSR L5 MSR NSE RSR G5; lia) end.
    clear CTc. rename CTc' into CTc.
    step.                                        (* jal GetCurrentThreadStats *)
    call_sp (F_aalloc3.thread_stats_spec RNG1 (al_ctx L) (al_t L) lo);
      [rewrite ?unsigned_lit by lia; match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end
      | exact CEIL| rewrite ?unsigned_lit by lia; clear - LO SPR; lia| exact MI| reflexivity| exact TIc| exact TKc| exact T88
      | exact TSD| exact CTc| clear - CA2; lia| clear - CA3; lia| unboxed TA5| exact TA3|].
    try clear ST.
    match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    try rename MI0 into MI.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (USJ' : u64arr asegs mm (al_t L + 2800) sj)
        by (unbox USJ; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MU5| exact WM0|]; rewrite LSJ; change (Z.of_nat 46) with 46;
            cbn [disjoint_from]; unbox TA5; unbox TA4; unbox LST; unbox SCL; destruct SCL as (SCT & _);
            pose proof (ad_t_ptr _ ALO) as ATPd; unfold adisj in ATPd; unfold iclr, sclr, AIMG_LO, AIMG_HI, KLS in *;
            clear - TA5 TA4 TA3 LST SCT ATPd CEIL LO SHL2 SHB WR WB LMS LNSE LRSR L5 MSR NSE RSR G5; lia) end.
    clear USJ MU5. rename USJ' into USJ.
    aload USJ 12 (al_t L + 2800 + 96).           (* ld a3,96(a0) *)
    aload USJ 11 (al_t L + 2800 + 88).           (* ld a4,88(a0) *)
    step. step.                                  (* ld a2,0(s0); ld a1,8(s0) *)
    zstep. zstep.                                (* add a3,a3,s2; add a4,a4,1 *)
    (* the two stats stores: image cells checked against the thread block's iclr; heap cells boxed, moved after *)
    clear H1a. box UPA. box LH16. box LH24. box PSZ. box CTc. unbox TA5. unfold iclr, AIMG_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in TA5.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(al_t L + 2888, al_t L + 2904)] mm) as MU8; pose proof (wmono_refl asegs mm) as WM8 end.
    astore USJ 11.                               (* sd a4,88(a0) *)
    astore USJ 12.                               (* sd a3,96(a0) *)
    unbox UPA. unbox LH16. unbox LH24. unbox PSZ. unbox CTc.
    lazymatch type of UPA with u64arr _ _ ?A ?ws =>
      assert (UPA' : u64arr asegs _ A ws)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact UPA| exact MU8| exact WM8|]; rewrite ?upd_length, LPLm; cbn [disjoint_from];
            pose proof (ad_t_ptr _ ALO) as ATPd; unfold adisj in ATPd; clear - ATPd LORD WB WR; lia) end.
    clear UPA. rename UPA' into UPA.
    trc MU8 WM8 LH16 ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox LST; clear - LST LMS LNSE LRSR L5; lia).
    trc MU8 WM8 LH24 ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox LST; clear - LST LMS LNSE LRSR L5; lia).
    trc MU8 WM8 PSZ ltac:(cbn [disjoint_from cells_size csize Nat.add]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia; unbox TA4;
                          unfold sclr, KLS in TA4; clear - TA4 SHL2 SHB SHN; lia).
    trc MU8 WM8 CTc ltac:(cbn [disjoint_from cells_size csize Nat.add];
                          pose proof (ad_t_ctx _ ALO) as ATCd; unfold adisj in ATCd; clear - ATCd; lia).
    clear MU8 WM8. box TA5.
    (* the tail: UnmapOrDie(map_beg, map_size) *)
    step. step.                                  (* mv a0,a2; li a2,0 *)
    do 4 step. step.                             (* the reloads of ra, s0 .. s2; add sp,32 *)
    release_frame FR ST (bv_unsigned sp).
    step.                                        (* j UnmapOrDie *)
    (* UnmapOrDie on the chunk's mapping: the model's AMunmap *)
    apply evtF_done. rewrite aembed_vis. cbn [aev_tree].
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (RMC5 : F_ammap.rmap_cells mm) by exact (conj Q1 (conj Q2 (conj Q3 (conj Q4 Q5)))) end.
    eapply UNM.
    all: try (lazymatch goal with
      | |- stk _ _ _ _ => exact ST
      | |- mem_inv _ _ => assumption
      | |- ATOP <= _ => exact CEIL
      | |- _ <= _ - UNM_STK => unfold UNM_STK; clear - LO; lia
      | |- @eq word _ _ => reflexivity
      | |- _ mod 4096 = 0 => first [exact G1 | exact MSM]
      | |- 0 < _ => clear - MSR NSE RSR G5; lia
      | |- AIMG_HI <= _ => unfold AIMG_HI; clear - GM; lia
      | |- _ + _ <= ATOP => exact G3
      | |- F_ammap.rmap_cells _ => exact RMC5
      | |- rng _ AddrAU.img_lo _ => exact RIMG
      | |- rng _ _ _ => first [assumption | solve_rng]
      end).
    (* the end: KONT at st' = n_chunks - 1, the array with the last entry in the chunk's place *)
    intros RNG2 m6 f0 f1 f2 g0 g1 g2 g3 g4 g5 g6 g7 f3 f4 f5 f6 FP2 MUu NONE MI2 ST2 RMC6.
    cbn beta. rewrite Z.eqb_refl. unfold UNM_STK in MUu.
    lazymatch type of MU0 with munch ?W0 _ _ =>
      assert (MUF : munch W0 m m6)
        by (eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUu];
            intros xq OK; cbn [outside] in OK |- *; destruct OK as (O1 & _ & _ & _ & _ & O6 & _);
            split; [lia| split; [exact O6| exact I]]]) end.
    set (order' := firstn (pred (length order)) (upd order i (CSec lmb lms ln))).
    assert (PERM' : Permutation cs (CSec mb ms n :: order')).
    { eapply perm_trans; [apply Permutation_sym; exact PERM|]. unfold order'. apply swap_remove_perm; assumption. }
    assert (LO' : length order' = pred (length order)) by (unfold order'; rewrite length_firstn, upd_length; lia).
    assert (AWF' : asec_wf L (set_nsec (a_nsec st - 1) st) order').
    { unfold asec_wf. cbn [a_ptr_array a_nres a_nsec set_nsec].
      refine (conj ALO (conj WP (conj WR (conj _ (conj _ (conj _ _)))))).
      - rewrite LO'. lia.
      - lia.
      - rewrite Forall_forall. intros c IN. rewrite Forall_forall in WF1. apply WF1.
        eapply Permutation_in; [apply Permutation_sym; exact PERM'| right; exact IN].
      - apply (sec_disjoint_tail (CSec mb ms n)). eapply sec_disjoint_perm; [exact PERM'| exact WD]. }
    assert (AARR' : asec_arr L (set_nsec (a_nsec st - 1) st) order' m6).
    { change (munch (W8L L (bv_unsigned sp) (a_nsec st) lmb mb ms) m m6) in MUF.
      assert (NSB : 0 <= a_nsec st <= 1048576) by (clear - WB WR; lia).
      assert (NDo : List.NoDup order)
        by (destruct WD as [ND _]; eapply Permutation_NoDup; [apply Permutation_sym; exact PERM| exact ND]).
      assert (INo : forall j c, nth_error order j = Some c -> In c cs)
        by (intros j c E; eapply Permutation_in; [exact PERM| eapply nth_error_In; exact E]).
      assert (SEP : forall j1 j2 c1 c2, nth_error order j1 = Some c1 -> nth_error order j2 = Some c2 -> j1 <> j2 ->
                      sec_mb c1 + sec_ms c1 <= sec_mb c2 \/ sec_mb c2 + sec_ms c2 <= sec_mb c1).
      { intros j1 j2 c1 c2 E1 E2 NE. destruct WD as [_ PW]. apply PW; [exact (INo _ _ E1)| exact (INo _ _ E2)|].
        intros EC. subst c2. apply NE. eapply (proj1 (List.NoDup_nth_error order) NDo);
          [apply nth_error_Some; rewrite E1; discriminate| rewrite E1, E2; reflexivity]. }
      (* the array: its first n_chunks - 1 words are order''s, its last word joins the junk *)
      rewrite ?Nat2Z.id in UPA.
      assert (MO : map (fun c0 => Z_to_bv 64 (sec_mb c0)) order'
                   = firstn (pred (length order)) (upd (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) i (Z_to_bv 64 lmb)))
        by (unfold order'; rewrite map_firstn', map_upd; reflexivity).
      assert (LWS : length (upd (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) i (Z_to_bv 64 lmb)) = length order)
        by (rewrite upd_length; exact LPLm).
      rewrite <- (firstn_skipn (pred (length order)) (upd (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) i (Z_to_bv 64 lmb)))
        in UPA.
      apply u64arr_app in UPA. destruct UPA as (UA1 & UA2).
      rewrite length_firstn, LWS, Nat.min_l in UA2 by lia.
      pose proof (junk_of_u64arr' _ _ _ UA2) as JA2. rewrite length_skipn, LWS in JA2.
      replace (8 * Z.of_nat (length order - pred (length order))) with 8 in JA2 by (clear - NPOS; lia).
      clear UA2.
      exists order'. split; [apply Permutation_refl|]. cbn [a_nsec a_nres set_nsec].
      refine (conj _ (conj _ _)).
      - rewrite MO. eapply u64arr_munch; [exact UA1| exact MUu|]. rewrite length_firstn, LWS, Nat.min_l by lia.
        cbn [disjoint_from]. unbox SCL. destruct SCL as (_ & _ & _ & SCP & _).
        clear - SCP PA3 CEIL LO NPOS LORD NSB WB WR MSR NSE RSR G5. lia.
      - replace (8 * (a_nres st - (a_nsec st - 1))) with (8 + 8 * (a_nres st - a_nsec st)) by ring.
        apply junk_merge; [| | lia| clear - WB; lia].
        + replace (al_ptr_array L + 8 * (a_nsec st - 1)) with (al_ptr_array L + 8 * Z.of_nat (pred (length order)))
            by (clear - LORD NPOS; lia).
          eapply junk_munch; [exact JA2| exact MUu| lia|]. cbn [disjoint_from].
          unbox SCL. destruct SCL as (_ & _ & _ & SCP & _).
          clear - SCP PA3 CEIL LO NPOS LORD NSB WB WR MSR NSE RSR G5. lia.
        + replace (al_ptr_array L + 8 * (a_nsec st - 1) + 8) with (al_ptr_array L + 8 * a_nsec st) by ring.
          eapply junk_munch; [exact JPA| exact MUF| clear - WB; lia|]. unfold W8L. cbn [disjoint_from].
          unbox SCL. destruct SCL as (_ & _ & _ & SCP & _). unbox LSP. unbox PA4. unfold sclr, KLS in PA4.
          pose proof (ad_t_ptr _ ALO) as ATPd. unfold adisj in ATPd.
          repeat split.
          all: first [ clear - PA3 CEIL LO WB WR; lia | clear - PIMG WB; lia | clear - WB WR; lia | clear - ATPd WB WR; lia
                     | clear - LSP LMS LNSE LRSR L5 WB WR; lia | clear - SCP WB WR MSR NSE RSR G5; lia
                     | clear - PA4 SHL2 SHB WB WR; lia ].
      - intros j c NJ.
        assert (JL : (j < pred (length order))%nat) by (rewrite <- LO'; apply nth_error_Some; rewrite NJ; discriminate).
        unfold order' in NJ. rewrite nth_error_firstn_lt in NJ by exact JL.
        destruct (Nat.eq_dec j i) as [-> | NJI].
        + (* the moved entry: the last chunk, its index word now i *)
          rewrite nth_error_upd_here in NJ by lia. injection NJ as <-.
          assert (NIL : pred (length order) <> i) by lia.
          pose proof (ACH _ _ NLc) as CHl. rewrite (proj2 (Nat.eqb_neq _ _) NIL) in CHl.
          destruct CHl as (lv & LV & CHl). exists lv.
          split; [unfold sec_live in *; cbn [a_live set_nsec]; exact LV|].
          pose proof (SEP _ _ _ _ NLc NTH NIL) as DML. cbn [sec_mb sec_ms] in DML.
          pose proof CHl as CHh. cbn [asec_chunk] in CHh. destruct CHh as (HDl & _). apply hdr_split in HDl.
          destruct HDl as (HDl1 & _).
          eapply (asec_chunk_rehead L _ m m6 lmb lms ln); [exact MUF| exact WFl| | | | exact CHl].
          * eapply (range_vs_W8L L lmb lms ln mb ms n (bv_unsigned sp) lo (a_nsec st) lmb _ _ ALO WFl WFc CEIL LO);
              clear - NSB DML LMS LNSE LRSR L5; lia.
          * eapply (shadow_vs_W8L L lmb lms ln mb ms n (bv_unsigned sp) lo (a_nsec st) lmb lms ln ALO WFl WFc WFl CEIL LO);
              clear - NSB DML; lia.
          * apply hdr_join.
            -- eapply rw_cells_munch; [exact HDl1| exact MUF|]. cbn [cells_size csize Nat.add].
               eapply (range_vs_W8L L lmb lms ln mb ms n (bv_unsigned sp) lo (a_nsec st) lmb _ _ ALO WFl WFc CEIL LO);
                 clear - NSB DML LMS LNSE LRSR L5; lia.
            -- apply (rw_cells_app _ _ (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln))] [C8 (Z_to_bv 64 (Z.of_nat i))]).
               split.
               ++ eapply rw_cells_munch; [exact LH16| exact MUu|]. cbn [disjoint_from cells_size csize Nat.add].
                  clear - DML L3 CEIL LO LMS LNSE LRSR L5; lia.
               ++ replace (lmb + 16 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (needed_size ln))])) with (lmb + 24)
                    by (cbn; lia).
                  eapply rw_cells_munch; [exact LH24| exact MUu|]. cbn [disjoint_from cells_size csize Nat.add].
                  clear - DML L3 CEIL LO LMS LNSE LRSR L5; lia.
        + (* any other entry: untouched by W8 *)
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AKit.nth_error_upd_other in NJ by lia.
          pose proof (ACH _ _ NJ) as CHc. rewrite (proj2 (Nat.eqb_neq _ _) NJI) in CHc.
          destruct CHc as (lv & LV & CHc). exists lv.
          split; [unfold sec_live in *; cbn [a_live set_nsec]; exact LV|].
          assert (NJL : j <> pred (length order)) by lia.
          destruct c as [c1 c2| cb cms cn]; [cbn [asec_chunk] in CHc; contradiction|].
          assert (WFcc : sec_wf1 L (CSec cb cms cn)) by (rewrite Forall_forall in WF1; apply WF1; exact (INo _ _ NJ)).
          pose proof WFcc as WC0. cbn [sec_wf1] in WC0. destruct WC0 as (CW1 & CW2 & CW3 & CW4 & CW5 & CW6 & _).
          pose proof (sec_facts cn ltac:(lia) CW6) as (_ & _ & _ & CRSR & _ & CNSE & _ & CMSR & _). rewrite <- CW4 in CMSR.
          pose proof (SEP _ _ _ _ NJ NTH NJI) as D1. pose proof (SEP _ _ _ _ NJ NLc NJL) as D2.
          cbn [sec_mb sec_ms] in D1, D2.
          eapply (asec_chunk_munch L _ m m6); [exact MUF| exact WFcc| | | exact CHc].
          * eapply (range_vs_W8L L cb cms cn mb ms n (bv_unsigned sp) lo (a_nsec st) lmb _ _ ALO WFcc WFc CEIL LO);
              clear - NSB D1 D2 LMS LNSE LRSR L5 CMSR CNSE CRSR CW5; lia.
          * eapply (shadow_vs_W8L L cb cms cn mb ms n (bv_unsigned sp) lo (a_nsec st) lmb lms ln ALO WFcc WFc WFl CEIL LO);
              clear - NSB D1; lia. }
    assert (AIN' : asec_inst L m6).
    { pose proof (lock_cells_inv _ LK4) as (_ & LK3).
      unfold asec_inst. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - fr6 MUu IP.
      - eexists. fr6 MUu ISRT.
      - pose proof (junk_of_u64arr' _ _ _ SA) as J. rewrite ?upd_length, SAL in J.
        eapply junk_munch; [exact J| exact MUu| lia| cbn [disjoint_from]; lia].
      - pose proof (junk_of_u64arr' _ _ _ SA2) as J. rewrite SA2L in J.
        eapply junk_munch; [exact J| exact MUu| lia| cbn [disjoint_from]; lia].
      - fr6 MUu LK3.
      - pose proof (junk_of_cells _ _ _ S16c) as J. cbn [cells_size csize Nat.add] in J.
        eapply junk_munch; [exact J| exact MUu| lia| cbn [disjoint_from]; lia]. }
    (* the primary space's shadow, and the chunk's shadow apart from it (the chunk is apart from the reserve) *)
    pose proof (alayout_space _ ALO) as (SB1 & SB2 & _ & _). pose proof (ao_space _ ALO) as (SR1 & SR2).
    unfold K_SPACE_SIZE, K_SPACE_EXTRA in SB2.
    assert (PSL : 2201439137792 <= shad (al_space_beg L))
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unfold ASHOFF; clear - SB1; Z.div_mod_to_equations; lia).
    assert (PSE : shad (al_space_beg L) + shlen K_REGION <= 17594333495296)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; unfold ASHOFF, K_REGION; clear - SB2 ATHI; Z.div_mod_to_equations; lia).
    assert (CHS : shad mb + shlen ms <= shad (al_space_beg L) \/ shad (al_space_beg L) + shlen K_REGION <= shad mb).
    { pose proof SCL as SCL'. unbox SCL'. destruct SCL' as (_ & _ & SCR & _).
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF, K_REGION.
      clear - SCR SR1 SR2 G1 MSM MSR NSE RSR G5. Z.div_mod_to_equations. lia. }
    assert (AP0' : aprim0 L m6).
    { unfold aprim0 in PZ |- *. eapply azero_munch; [exact PZ| exact MUF| clear - PSL; lia| clear - PSE; lia|].
      cbn [disjoint_from]. unbox PA4. unbox TA4. unbox L2. unbox G2. unfold sclr, ablk, KLS, AIMG_HI in *.
      repeat split.
      all: first [ clear - PSE PSL ATLO CEIL LO; lia | clear - PSL; lia
                 | clear - PA4 PA3 PSE PSL WR WB; lia | clear - TA4 TA3 PSE PSL; lia
                 | clear - L2 L3 PSE PSL LMS LNSE LRSR L5; lia | clear - G2 G3 PSE PSL MSR NSE RSR G5; lia
                 | clear - CHS; lia ]. }
    assert (ASZ' : ashz L order' m6).
    { (* the chunk's shadow is zero (PoisonShadow); the rest of the shadow is outside W8's footprint *)
      change (munch (W8L L (bv_unsigned sp) (a_nsec st) lmb mb ms) m m6) in MUF.
      assert (AZ6 : azero m6 (shad mb) (shlen ms)).
      { eapply azero_of_cb; [exact SHL| exact SHN| lia|].
        eapply rw_cells_munch; [exact PSZ| exact MUu|]. cbn [disjoint_from cells_size csize Nat.add].
        rewrite ?Nat.add_0_r, ?Z2Nat.id by lia. unbox G2. unfold ablk, KLS in G2.
        clear - G2 G3 SHL2 SHB CEIL LO ATLO. lia. }
      intros xa XR XH XC.
      assert (XB : 2147446784 <= shad xa /\ shad xa + 1 <= 17594333495296).
      { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF, KLS, AIMG_HI, K_HIGH_MEM in XR |- *. clear - XR ATHI. Z.div_mod_to_equations. lia. }
      assert (XIN : (mb <= xa < mb + ms) \/ (xa < mb \/ mb + ms <= xa)) by (clear - XB; lia).
      destruct XIN as [XI | XO].
      - destruct AZ6 as (AZ & _). replace (shad xa) with (shad mb + (shad xa - shad mb)) by ring. apply AZ.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. clear - XI G1 MSM. Z.div_mod_to_equations. lia.
      - assert (XCc : Forall (fun ch => ~ (sec_mb ch <= xa < sec_mb ch + sec_ms ch)) cs).
        { rewrite Forall_forall in XC |- *. intros c IN.
          assert (IN2 : In c (CSec mb ms n :: order')) by (eapply Permutation_in; [exact PERM'| exact IN]).
          destruct IN2 as [<- | IN2]; [cbn [sec_mb sec_ms]; clear - XO; lia| apply XC; exact IN2]. }
        rewrite (MUF (wa (shad xa))); [exact (SHZ xa XR XH XCc)|].
        rewrite wa_unsigned by (clear - XB; lia).
        eapply (disjoint_outside _ (shad xa) 1); [| clear - XB; lia].
        unfold W8L. cbn [disjoint_from]. unbox PA4. unbox TA4. unbox L2. unbox G2.
        unfold sclr, ablk, KLS, AIMG_HI in *.
        repeat split.
        all: first [ clear - XB ATLO CEIL LO; lia | clear - XB; lia | clear - XB PA4 WB WR; lia | clear - XB TA4; lia
                   | clear - XB L2 LMS LNSE LRSR L5; lia | clear - XB G2; lia
                   | rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; clear - XO G1 MSM; Z.div_mod_to_equations; lia ]. }
    assert (INl' : In (CSec lmb lms ln) order) by (eapply nth_error_In; exact NLc).
    assert (MUL : munch (ARecycleS.lda_W L st order mb ms (AINSTANCE + 688) sp ARecycleS.LDA_STK) m m6).
    { eapply munch_weaken; [| exact MUF].
      intros xq OK. unfold ARecycleS.lda_W, ARecycleS.LDA_STK in OK. apply outside_app in OK. destruct OK as (OK1 & OK2).
      cbn [outside] in OK1 |- *. destruct OK1 as (O1 & O2 & _ & O4 & O5 & O6 & O7 & _).
      pose proof (outside_sec_hdr _ _ _ _ _ INl' OK2) as OH. unfold AINSTANCE in O2.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))); clear - O1 O2 O4 O5 O6 O7 OH WB; lia. }
    assert (AINF' : ainstance L (set_nsec (a_nsec st - 1) st) m6).
    { pose proof (lock_cells_inv _ LK4) as (L680 & _).
      unfold ainstance. cbn [a_nres a_nsec set_nsec].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - fr6 MUu I32.
      - fr6 MUu I48.
      - fr6 MUu I64.
      - fr6 MUu I72.
      - match type of I112 with rw_cells _ _ _ [C8 _; C8 ?v] =>
          replace (Z_to_bv 64 (a_nsec st - 1)) with v by (rewrite ?unsigned_lit by lia; f_equal; lia) end.
        fr6 MUu I112.
      - fr6 MUu L680.
      - fr6 MUu I984.
      - fr6 MUu I40.
      - fr6 MUu I56. }
    assert (M3' : F_aensure.m3_cells L m6).
    { refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))) (conj (conj _ (conj _ (conj _ (conj _ _))))
              (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
      (*               (   , proof only): the twenty frame moves, one fact group per sentence (the same per-goal order as the
         11-15 try chain; one sentence was 1.6-2.0 s) *)
      all: try first [ fr6 MUu P1 | fr6 MUu P2 | fr6 MUu P3 | fr6 MUu P4 | fr6 MUu P5 | fr6 MUu P6 | fr6 MUu P7 ].
      all: try first [ fr6 MUu Q1 | fr6 MUu Q2 | fr6 MUu Q3 | fr6 MUu Q4 | fr6 MUu Q5 ].
      all: try first [ fr6 MUu TIc | fr6 MUu TKc | fr6 MUu T88 | fr6 MUu TSD ].
      all: try first [ fr6 MUu M3a | fr6 MUu M3b | fr6 MUu M3c | fr6 MUu M3d ].
      eapply rw_cells_munch; [exact CTc| exact MUu|]. cbn [disjoint_from cells_size csize Nat.add].
      unbox SCL. destruct SCL as (_ & SCC & _). clear - SCC CA3 CIMG CEIL LO MSR NSE RSR G5. lia. }
    (* r6 (p): the thread's stats array, as the two stores left it, across UnmapOrDie *)
    assert (STSF : exists sj', u64arr asegs m6 (al_t L + 2800) sj' /\ length sj' = 46%nat).
    { eexists. split; [eapply u64arr_munch; [exact USJ| exact MUu|]| rewrite ?upd_length; exact LSJ].
      rewrite ?upd_length, LSJ. change (8 * Z.of_nat 46) with 368. cbn [disjoint_from].
      unbox SCL. destruct SCL as (SCT & _). clear - SCT TA3 CEIL LO. lia. }
    eapply (KONT (set_nsec (a_nsec st - 1) st) order' RNG2 m6);
      [exact (AFpKeep.fp_keep_le_r _ _ _ _ FPW FP2)| reflexivity| exact PERM'| exact AWF'| exact AARR'| exact AIN'
      | exact AP0'| exact ASZ'| exact MUL| exact AINF'| exact STSF| exact M3'| exact MI2| exact ST2].
  Qed.

  (**               (    (4), proof only): the part of lda_spec from cut point 2 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma lda_cut2 :
      forall (RNG : footprint),
      forall (R : Type),
      forall (k : astate → AM R),
      forall (Q : R → footprint → machine_state → Prop),
      forall (ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : amem),
      forall (L : alayout),
      forall (st : astate),
      forall (cs order : list achunk),
      forall (i : nat),
      forall (mb ms n lo : Z),
      forall (sj : list word),
      forall (CEIL : ATOP <= lo),
      forall (LO : lo <= bv_unsigned sp - 2048),
      forall (bsj : list byte),
      forall (m0 : amem),
      forall (lmb : Z),
      forall (m1 : amem),
      forall (s16 s24 : word),
      forall (m3 : amem),
      forall (ARL : arelro m),
      forall (NTH : nth_error order i = Some (CSec mb ms n)),
      forall (WFS : asec_wf L st cs),
      forall (ARC : ARecycleS.asec_arr_rc L st cs order i m),
      forall (INST : asec_inst L m),
      forall (PZ : aprim0 L m),
      forall (SHZ : ashz L cs m),
      forall (AINS : ainstance L st m),
      forall (SSEP : boxed (AddrAU.d__ZN6__asanL8instanceE + 688 + 32 <= mb ∨ mb + ms <= AddrAU.d__ZN6__asanL8instanceE + 688 + 16)),
      forall (M3 : F_aensure.m3_cells L m),
      forall (USJ : boxed (u64arr asegs m (al_t L + 2800) sj)),
      forall (LSJ : length sj = 46%nat),
      forall (RIMG : rng_aimg RNG),
      forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
      forall (RMB : rng RNG mb ms),
      forall (RSH : rng RNG (shad mb) (shlen ms)),
      forall (RPA : rng RNG (al_ptr_array L) (8 * a_nres st)),
      forall (RS16 : rng RNG (AddrAU.d__ZN6__asanL8instanceE + 688 + 16) 16),
      forall (RTT : rng RNG (al_t L) 4096),
      forall (RCX : rng RNG (al_ctx L) 4096),
      forall (RSC : RSEC cs RNG),
      forall (KONT : ∀ (st' : astate) (cs' : list achunk) (RNG' : footprint) (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' → st' = set_nsec (a_nsec st - 1) st → cs ≡ₚ CSec mb ms n :: cs' → asec_wf L st' cs' → asec_arr L st' cs' m' → asec_inst L m' → aprim0 L m' → ashz L cs' m' → munch (ARecycleS.lda_W L st order mb ms (AddrAU.d__ZN6__asanL8instanceE + 688) sp ARecycleS.LDA_STK) m m' → ainstance L st' m' → (∃ sj' : list word, u64arr asegs m' (al_t L + 2800) sj' ∧ length sj' = 46%nat) → F_aensure.m3_cells L m' → mem_inv asegs m' → stk asegs m' lo (bv_unsigned sp) → implS asegs RNG' (aembed ATOP (k st')) (epostF Q) (MS (mkR ra sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))),
      forall (ALO : alayout_ok L),
      forall (WP : a_ptr_array st = al_ptr_array L),
      forall (WR : a_nres st mod 16384 = 0 ∧ 0 <= a_nres st <= 1048576),
      forall (WL : Z.of_nat (length cs) = a_nsec st),
      forall (WB : 0 <= a_nsec st <= a_nres st),
      forall (WF1 : Forall (sec_wf1 L) cs),
      forall (WD : sec_disjoint cs),
      forall (PERM : order ≡ₚ cs),
      forall (JPA : junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))),
      forall (ACH : ∀ (j : nat) (ch : achunk), nth_error order j = Some ch → if (j =? i)%nat then ARecycleS.asec_chunk_rc m ch (Z.of_nat j) else ∃ lv : bool, (lv = true ↔ sec_live st ch) ∧ asec_chunk m ch (Z.of_nat j) lv),
      forall (INch : In (CSec mb ms n) cs),
      forall (WFc : sec_wf1 L (CSec mb ms n)),
      forall (HJ : junk_at m (mb + 32) (ms - 32)),
      forall (x14 : amem),
      forall (HW : wr_at asegs x14 (shad mb) (shlen ms)),
      forall (I32 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (I48 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (I64 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)]),
      forall (I72 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x48)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (I984 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x3d8)) [C1 (Z_to_bv 8 0)]),
      forall (I40 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (I56 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (IP : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x50)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (srt : byte),
      forall (IJ1 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) 32),
      forall (IJ2 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) 512),
      forall (IJ3 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) 16),
      forall (G1 : mb mod 4096 = 0),
      forall (G2 : boxed (ablk mb (mb + ms))),
      forall (G3 : mb + ms <= ATOP),
      forall (G4 : ms = sec_map_size n),
      forall (G5 : 64512 < n <= AREQMAX),
      forall (G6 : is_primary n = false),
      forall (SCL : boxed (sec_clear L mb ms)),
      forall (RSE : rounded_size n = (n + 7) / 8 * 8),
      forall (RSR : n <= rounded_size n <= n + 7),
      forall (NSE : needed_size n = rounded_size n + 4096),
      forall (MSR : needed_size n + 4096 <= ms <= needed_size n + 8191),
      forall (MSM : ms mod 4096 = 0),
      forall (GM : (addr! AIMG_HI) <= mb),
      forall (LORD : Z.of_nat (length order) = a_nsec st),
      forall (NPOS : (i < length order)%nat),
      forall (TA1 : al_t L mod 4096 = 0),
      forall (TA2 : 4096 <= al_t L),
      forall (TA3 : al_t L + 4096 <= ATOP),
      forall (TA4 : boxed (sclr (al_t L) 4096)),
      forall (TA5 : boxed (iclr (al_t L) 4096)),
      forall (PIMG : (addr! AIMG_HI) <= al_ptr_array L),
      forall (PA1 : al_ptr_array L mod 4096 = 0),
      forall (PA2 : 4096 <= al_ptr_array L),
      forall (PA3 : al_ptr_array L + 8388608 <= ATOP),
      forall (PA4 : boxed (sclr (al_ptr_array L) 8388608)),
      forall (PA5 : boxed (iclr (al_ptr_array L) 8388608)),
      forall (LPLm : length (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) = length order),
      forall (lms ln : Z),
      forall (NLc : nth_error order (Init.Nat.pred (length order)) = Some (CSec lmb lms ln)),
      forall (INl : In (CSec lmb lms ln) cs),
      forall (WFl : sec_wf1 L (CSec lmb lms ln)),
      forall (L1 : lmb mod 4096 = 0),
      forall (L2 : boxed (ablk lmb (lmb + lms))),
      forall (L3 : lmb + lms <= ATOP),
      forall (L4 : lms = sec_map_size ln),
      forall (L5 : 64512 < ln <= AREQMAX),
      forall (L6 : is_primary ln = false),
      forall (LRSR : ln <= rounded_size ln <= ln + 7),
      forall (LNSE : needed_size ln = rounded_size ln + 4096),
      forall (LMS : needed_size ln + 4096 <= lms <= needed_size ln + 8191),
      forall (LGM : (addr! AIMG_HI) <= lmb),
      forall (LMR : 0 <= lmb + 24 < 2 ^ 64),
      forall (RLM : rng RNG lmb lms),
      forall (LST : boxed (lmb + lms <= al_t L ∨ al_t L + 4096 <= lmb)),
      forall (LSC : boxed (lmb + lms <= al_ctx L ∨ al_ctx L + 65536 <= lmb)),
      forall (LSP : boxed (lmb + lms <= al_ptr_array L ∨ al_ptr_array L + 8388608 <= lmb)),
      forall (DL : boxed (lmb = mb ∨ lmb + lms <= mb ∨ mb + ms <= lmb)),
      forall (EVL : nth (Z.to_nat (a_nsec st - 1)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 lmb),
      forall (lidx : Z),
      forall (SAL : length (words_of_bytes bsj) = 4%nat),
      forall (bsj2 : list byte),
      forall (SA2 : u64arr asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) (words_of_bytes bsj2)),
      forall (SA2L : length (words_of_bytes bsj2) = 64%nat),
      forall (P1 : rw_cells asegs x14 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (P2 : rw_cells asegs x14 (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)]),
      forall (P3 : rt_real_mem x14),
      forall (P4 : rw_cells asegs x14 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
      forall (P5 : rw_cells asegs x14 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
      forall (P6 : rw_cells asegs x14 AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]),
      forall (P7 : rw_cells asegs x14 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)) [C8 (Z_to_bv 64 18446744073709551615)]),
      forall (Q1 : rw_cells asegs x14 (addr! (AddrAU.d_stdout + 0xe0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)]),
      forall (Q2 : rw_cells asegs x14 AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]),
      forall (Q3 : rw_cells asegs x14 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (Q4 : rw_cells asegs x14 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)]),
      forall (Q5 : rw_cells asegs x14 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)]),
      forall (TIc : rw_cells asegs x14 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
      forall (TKc : rw_cells asegs x14 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
      forall (T88 : rw_cells asegs x14 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
      forall (TSD : rw_cells asegs x14 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]),
      forall (CTc : boxed (rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])),
      forall (M3a : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (M3b : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (M3c : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (M3d : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (CIMG : (addr! AIMG_HI) <= al_ctx L),
      forall (CA1 : al_ctx L mod 4096 = 0),
      forall (CA2 : 4096 <= al_ctx L),
      forall (CA3 : al_ctx L + 65536 <= ATOP),
      forall (CA4 : boxed (sclr (al_ctx L) 65536)),
      forall (CA5 : boxed (iclr (al_ctx L) 65536)),
      forall (SHL : (addr! AIMG_HI) <= shad mb),
      forall (SHL2 : 2147450880 <= shad mb),
      forall (SHN : 0 <= shlen ms),
      forall (SHB : shad mb + shlen ms <= 17594333495296),
      forall (sjunk : list byte),
      forall (SJL : length sjunk = Z.to_nat (shlen ms)),
      forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
      forall (MU0 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (al_t L + 2800, al_t L + 3168); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m x14),
      forall (MU5 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m x14),
      forall (WM0 : wmono asegs m x14),
      forall (junk : list byte),
      forall (FR : rw_cells asegs x14 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (K0 : Z.land 4095 (mb + 4096) = 0),
      forall (AMOL : amo_aligned AW (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8))) = true),
      forall (EV : nth (Z.to_nat (Z.of_nat i)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 mb),
      forall (K1 : mb = mb),
      forall (K2 : Z.of_nat i < a_nsec st),
      forall (I112 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 (a_nres st)); C8 (Z_to_bv 64 (a_nsec st + -1))]),
      forall (ISRT : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]),
      forall (SA : u64arr asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) (upd (upd (words_of_bytes bsj) (Z.to_nat 1) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 1) (words_of_bytes bsj) (Z_to_bv 64 0)) + 1))) (Z.to_nat 2) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 2) (words_of_bytes bsj) (Z_to_bv 64 0)) - bv_unsigned (Z_to_bv 64 ms))))),
      forall (AMOS1 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0))) = true),
      forall (AMOS2 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c8))) = true),
      forall (S16c : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [C8 (amo_val AMO_ADD s16 (Z_to_bv 64 (0 - bv_unsigned (Z_to_bv 64 ms)))); C8 (amo_val AMO_ADD s24 (Z_to_bv 64 (0 - bv_unsigned (Z_to_bv 64 ms))))]),
      forall (LK4 : rw_cells asegs x14 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)]),
      forall (PCm : F_apoison.poison_cells m3),
      forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : word),
      forall (MI : mem_inv asegs x14),
      forall (ST : stk asegs x14 lo (bv_unsigned sp + -32)),
      forall (PSZ : rw_cells asegs x14 (shad mb) [CB (Z.to_nat (shlen ms)) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen ms)))]),
      forall (H1a : rw_cells asegs x14 mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms)]),
      forall (LH16 : rw_cells asegs x14 (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln))]),
      forall (LH24 : rw_cells asegs x14 (lmb + 24) [C8 (Z_to_bv 64 (Z.of_nat i))]),
      forall (UPA : u64arr asegs x14 (al_ptr_array L) (upd (map (λ ch : achunk, Z_to_bv 64 (sec_mb ch)) order) (Z.to_nat (Z.of_nat i)) (Z_to_bv 64 lmb))),
      evtF asegs RNG (λ ms' : machine_state, implS asegs RNG (aembed ATOP (large_dealloc st mb ms k)) (epostF Q) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv + 0xf4))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp (Z_to_bv 64 ATP) x x0 x1 (Z_to_bv 64 mb) (Z_to_bv 64 mb) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 x10 x11 x12 x13) F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv + 0xf4))) fc None x14 (seg_rom asegs)).
  Proof.
    intros RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO bsj m0 lmb m1 s16 s24 m3 ARL NTH WFS ARC INST PZ SHZ AINS SSEP M3 USJ LSJ RIMG RSTK RMB RSH RPA RS16 RTT RCX RSC KONT ALO WP WR WL WB WF1 WD PERM JPA ACH INch WFc HJ x14 HW I32 I48 I64 I72 I984 I40 I56 IP srt IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR RLM LST LSC LSP DL EVL lidx SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SPR MU0 MU5 WM0 junk FR K0 AMOL EV K1 K2 I112 ISRT SA AMOS1 AMOS2 S16c LK4 PCm x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 MI ST PSZ H1a LH16 LH24 UPA.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    (* FlushUnneededASanShadowMemory(map_beg, map_size): MemToShadow twice, then ReleaseMemoryPagesToOS *)
    assert (RLO : 0 <= mb <= 2147446784 \/ 17594333495296 <= mb <= 140737488355327)
      by (unbox G2; unfold ablk, AIMG_HI, KLS in G2; clear - G2 G3 ATHI MSR NSE RSR G5; lia).
    assert (RHI : 0 <= mb + ms <= 2147446784 \/ 17594333495296 <= mb + ms <= 140737488355327)
      by (unbox G2; unfold ablk, AIMG_HI, KLS in G2; clear - G2 G3 ATHI MSR NSE RSR G5; lia).
    step. step.                                  (* mv a0,s1; mv a1,s2 *)
    step.                                        (* jal FlushUnneededASanShadowMemory *)
    carve_frame 32%nat ST.
    step. step. step. step. step.                (* add sp,-32; sd ra / s0 / s1 / s2 *)                            
    step. step.                                  (* mv s0,a1; mv s1,a0 *)
    step.                                        (* jal MemToShadow *)
    lazymatch goal with |- evtF ?sg ?RN ?QQ ?ms0 =>
      apply (evtF_cut sg RN (evtF sg RN QQ) QQ ms0); [| intros ms' HH; exact HH] end.
    eapply (mts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mb);
      [unfold KLS; exact RLO| exact P1| exact P4| exact P5| exact RIMG|].
    intros b1' b2' b3' b4' b5' b6' b7' u0'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?v)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 v)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    step.                                        (* mv s2,a0 *)
    step.                                        (* add a0,s0,s1 *)
    setreg 10 (Z_to_bv 64 (mb + ms)) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
    step.                                        (* jal MemToShadow *)
    lazymatch goal with |- evtF ?sg ?RN ?QQ ?ms0 =>
      apply (evtF_cut sg RN (evtF sg RN QQ) QQ ms0); [| intros ms' HH; exact HH] end.
    eapply (mts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mb + ms));
      [unfold KLS; exact RHI| exact P1| exact P4| exact P5| exact RIMG|].
    intros c1' c2' c3' c4' c5' c6' c7' w0'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?v)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 v)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    step. step.                                  (* mv a1,a0; mv a0,s2 *)
    do 4 step. step.                             (* the reloads; add sp,32 *)
    release_frame FR0 ST (bv_unsigned sp - 32).
    step.                                        (* j ReleaseMemoryPagesToOS *)
    (* the model: poison0 is no event; release_shadow is rel_stmtA's madvise *)
    apply evtF_done. unfold large_dealloc, poison0. cbv zeta. rewrite aembed_release. cbn [aev_tree].
    assert (SHE : shad (mb + ms) = shad mb + shlen ms)
      by (rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; clear - G1; Z.div_mod_to_equations; lia).
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (AZS : azero mm (shad mb) (shlen ms)) by (eapply azero_of_cb; [exact SHL| exact SHN| lia| exact PSZ]);
      assert (RMC : F_ammap.rmap_cells mm) by exact (conj Q1 (conj Q2 (conj Q3 (conj Q4 Q5))));
      assert (ARR : arelro mm)
        by (eapply arelro_munch; [exact ARL| exact MU0|]; cbn [disjoint_from]; unbox TA5;
            unfold iclr, ARELRO_LO, ARELRO_HI, AIMG_LO, AIMG_HI in *;
            clear - TA5 PIMG LGM GM SHL2 CEIL LO ATLO WB; lia) end.
    eapply REL.
    all: try (lazymatch goal with
      | |- stk _ _ _ _ => rewrite ?unsigned_lit by lia; match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end
      | |- mem_inv _ _ => assumption
      | |- ATOP <= _ => exact CEIL
      | |- _ <= _ - REL_STK => unfold REL_STK; rewrite unsigned_lit by lia; clear - LO; lia
      | |- @eq word _ _ => reflexivity
      | |- 0 <= _ <= _ => rewrite SHE; clear - SHL2 SHN; lia
      | |- _ + PG < _ => unfold PG; rewrite SHE; clear - SHB; lia
      | |- F_ammap.rmap_cells _ => exact RMC
      | |- arelro _ => exact ARR
      | |- _ < _ -> _ =>
          let BE := fresh "BE" in intros BE; unfold rup, AsanCtrl.rdn, PG in BE |- *; rewrite SHE in BE |- *; split;
          [ eapply azero_sub; [exact AZS| | | ]; clear - SHL2 SHN SHB BE; Z.div_mod_to_equations; lia
          | eapply rng_sub'; [exact RSH|]; clear - SHL2 SHN SHB BE; Z.div_mod_to_equations; lia ]
      | |- rng _ AddrAU.img_lo _ => exact RIMG
      | |- rng _ _ _ => first [assumption | solve_rng]
      end).
    (* back from ReleaseMemoryPagesToOS (as from FlushUnneeded): the running munches across its frame *)
    all: try (lazymatch goal with |- stk _ _ _ _ => idtac end; rewrite (unsigned_lit (bv_unsigned sp + -32)); [replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia; exact ST| clear - LO CEIL ATLO SPR; lia]).
    intros RNG1 m5 d0 d1 d2 e0 e1 e2 e3 e4 e5 e6 e7 d3 d4 d5 d6 FP1 MUr WMr MIr STr.
    unfold REL_STK in MUr. rewrite ?unsigned_lit in MUr, STr by lia.
    (* ASysUnmapS r4: the release keeps what lies apart from its pages, which lie inside the chunk's shadow *)
    assert (FPW : AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG1).
    { eapply AFpKeep.fp_keep_widen; [| | exact FP1]; unfold rup, AsanCtrl.rdn, PG; rewrite ?SHE;
        clear - SHL2 SHN SHB; Z.div_mod_to_equations; lia. }
    clear RSH.
    pose proof (ao_ctx L ALO) as (_ & _ & _ & OCs & _).
    keep1 FPW RIMG ltac:(clear - SHL; lia).
    keep1 FPW RSTK ltac:(clear - SHB CEIL ATLO; lia).
    keep1 FPW RMB ltac:(first [unbox G2 | idtac]; unfold ablk, AIMG_HI, KLS in G2; clear - G2 SHL2 SHB; lia).
    keep1 FPW RPA ltac:(first [unbox PA4 | idtac]; unfold sclr, KLS in PA4; clear - PA4 PA3 SHL2 SHB WB WR WL LORD; lia).
    keep1 FPW RS16 ltac:(clear - SHL; lia).
    keep1 FPW RTT ltac:(first [unbox TA4 | idtac]; unfold sclr, KLS in TA4; clear - TA4 SHL2 SHB; lia).
    keep1 FPW RCX ltac:(unfold sclr, KLS in OCs; clear - OCs SHL2 SHB; lia).
    keep1 FPW RLM ltac:(first [unbox L2 | idtac]; unfold ablk, AIMG_HI, KLS in L2; clear - L2 SHL2 SHB; lia).
    clear OCs.
    lazymatch type of MUr with munch _ ?m1 ?m2 =>
      lazymatch type of MU0 with munch ?W0 _ _ =>
        assert (MU0r : munch W0 m m2)
          by (eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUr];
              intros xq OK; cbn [outside] in OK |- *; destruct OK as (O1 & _); split; [lia| exact I]]) end;
      lazymatch type of MU5 with munch ?W5 _ _ =>
        assert (MU5r : munch W5 m m2)
          by (eapply munch_trans; [exact MU5| eapply munch_weaken; [| exact MUr];
              intros xq OK; cbn [outside] in OK |- *; destruct OK as (O1 & _); split; [lia| exact I]]) end;
      assert (WM0r : wmono asegs m m2) by (eapply wmono_trans; [exact WM0| exact WMr]);
      clear MU0 MU5 WM0; rename MU0r into MU0; rename MU5r into MU5; rename WM0r into WM0;
      try clear ST; try match goal with H : mem_inv asegs m1 |- _ => clear H end;
      transport_after_call asegs m1 m2 MUr WMr; clear MUr WMr
    end.
    rename MIr into MI. rename STr into ST.
    iprefix.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?v)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 v)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    { exact (lda_cut3 RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO bsj m0 lmb m1 s16 s24 m3 ARL NTH WFS ARC INST PZ SHZ AINS SSEP M3 USJ LSJ RSC KONT ALO WP WR WL WB WF1 WD PERM JPA ACH INch WFc HJ m4 m5 HW I32 I48 I64 I72 I984 I40 I56 IP srt IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR LST LSC LSP DL EVL lidx SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SPR junk FR K0 AMOL EV K1 K2 I112 ISRT SA AMOS1 AMOS2 S16c LK4 PCm x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 PSZ H1a LH16 LH24 UPA RLO RHI junk0 b1' b2' b3' b4' b5' b6' b7' u0' c1' c2' c3' c4' c5' c6' c7' w0' SHE AZS RMC ARR RNG1 d0 d1 d2 e0 e1 e2 e3 e4 e5 e6 e7 d3 d4 d5 d6 FP1 MI ST FPW RIMG RSTK RMB RPA RS16 RTT RCX RLM MU0 MU5 WM0). }
  Qed.

  (**               (    (4), proof only): the part of lda_spec from cut point 1 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma lda_cut1 :
      forall (RNG : footprint),
      forall (R : Type),
      forall (k : astate → AM R),
      forall (Q : R → footprint → machine_state → Prop),
      forall (ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : amem),
      forall (L : alayout),
      forall (st : astate),
      forall (cs order : list achunk),
      forall (i : nat),
      forall (mb ms n lo : Z),
      forall (sj : list word),
      forall (CEIL : ATOP <= lo),
      forall (LO : lo <= bv_unsigned sp - 2048),
      forall (m0 : amem),
      forall (MI : mem_inv asegs m0),
      forall (ARL : arelro m),
      forall (NTH : nth_error order i = Some (CSec mb ms n)),
      forall (WFS : asec_wf L st cs),
      forall (ARC : ARecycleS.asec_arr_rc L st cs order i m),
      forall (INST : asec_inst L m),
      forall (PZ : aprim0 L m),
      forall (SHZ : ashz L cs m),
      forall (AINS : ainstance L st m),
      forall (SSEP : boxed (AddrAU.d__ZN6__asanL8instanceE + 688 + 32 <= mb ∨ mb + ms <= AddrAU.d__ZN6__asanL8instanceE + 688 + 16)),
      forall (s16 s24 : word),
      forall (S16c : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [C8 s16; C8 s24]),
      forall (M3 : F_aensure.m3_cells L m),
      forall (USJ : boxed (u64arr asegs m (al_t L + 2800) sj)),
      forall (LSJ : length sj = 46%nat),
      forall (RIMG : rng_aimg RNG),
      forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
      forall (RMB : rng RNG mb ms),
      forall (RSH : rng RNG (shad mb) (shlen ms)),
      forall (RPA : rng RNG (al_ptr_array L) (8 * a_nres st)),
      forall (RS16 : rng RNG (AddrAU.d__ZN6__asanL8instanceE + 688 + 16) 16),
      forall (RTT : rng RNG (al_t L) 4096),
      forall (RCX : rng RNG (al_ctx L) 4096),
      forall (RSC : RSEC cs RNG),
      forall (KONT : ∀ (st' : astate) (cs' : list achunk) (RNG' : footprint) (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' → st' = set_nsec (a_nsec st - 1) st → cs ≡ₚ CSec mb ms n :: cs' → asec_wf L st' cs' → asec_arr L st' cs' m' → asec_inst L m' → aprim0 L m' → ashz L cs' m' → munch (ARecycleS.lda_W L st order mb ms (AddrAU.d__ZN6__asanL8instanceE + 688) sp ARecycleS.LDA_STK) m m' → ainstance L st' m' → (∃ sj' : list word, u64arr asegs m' (al_t L + 2800) sj' ∧ length sj' = 46%nat) → F_aensure.m3_cells L m' → mem_inv asegs m' → stk asegs m' lo (bv_unsigned sp) → implS asegs RNG' (aembed ATOP (k st')) (epostF Q) (MS (mkR ra sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))),
      forall (ALO : alayout_ok L),
      forall (WP : a_ptr_array st = al_ptr_array L),
      forall (WR : a_nres st mod 16384 = 0 ∧ 0 <= a_nres st <= 1048576),
      forall (WL : Z.of_nat (length cs) = a_nsec st),
      forall (WB : 0 <= a_nsec st <= a_nres st),
      forall (WF1 : Forall (sec_wf1 L) cs),
      forall (WD : sec_disjoint cs),
      forall (PERM : order ≡ₚ cs),
      forall (UPA : u64arr asegs m0 (al_ptr_array L) (map (λ ch : achunk, Z_to_bv 64 (sec_mb ch)) order)),
      forall (JPA : junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))),
      forall (ACH : ∀ (j : nat) (ch : achunk), nth_error order j = Some ch → if (j =? i)%nat then ARecycleS.asec_chunk_rc m ch (Z.of_nat j) else ∃ lv : bool, (lv = true ↔ sec_live st ch) ∧ asec_chunk m ch (Z.of_nat j) lv),
      forall (INch : In (CSec mb ms n) cs),
      forall (WFc : sec_wf1 L (CSec mb ms n)),
      forall (H1a : rw_cells asegs m0 mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms)]),
      forall (H1b : rw_cells asegs m0 (mb + 16) [C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 (Z.of_nat i))]),
      forall (HJ : junk_at m (mb + 32) (ms - 32)),
      forall (HW : wr_at asegs m0 (shad mb) (shlen ms)),
      forall (I32 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (I48 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (I64 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096)]),
      forall (I72 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x48)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (I112 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 (a_nres st)); C8 (Z_to_bv 64 (a_nsec st))]),
      forall (I984 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x3d8)) [C1 (Z_to_bv 8 0)]),
      forall (I40 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (I56 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (IP : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x50)) [C8 (Z_to_bv 64 (al_ptr_array L))]),
      forall (srt : byte),
      forall (ISRT : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 srt]),
      forall (IJ1 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) 32),
      forall (IJ2 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) 512),
      forall (IJ3 : junk_at m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) 16),
      forall (G1 : mb mod 4096 = 0),
      forall (G2 : boxed (ablk mb (mb + ms))),
      forall (G3 : mb + ms <= ATOP),
      forall (G4 : ms = sec_map_size n),
      forall (G5 : 64512 < n <= AREQMAX),
      forall (G6 : is_primary n = false),
      forall (SCL : boxed (sec_clear L mb ms)),
      forall (RSE : rounded_size n = (n + 7) / 8 * 8),
      forall (RSR : n <= rounded_size n <= n + 7),
      forall (NSE : needed_size n = rounded_size n + 4096),
      forall (MSR : needed_size n + 4096 <= ms <= needed_size n + 8191),
      forall (MSM : ms mod 4096 = 0),
      forall (GM : (addr! AIMG_HI) <= mb),
      forall (LORD : Z.of_nat (length order) = a_nsec st),
      forall (NPOS : (i < length order)%nat),
      forall (TA1 : al_t L mod 4096 = 0),
      forall (TA2 : 4096 <= al_t L),
      forall (TA3 : al_t L + 4096 <= ATOP),
      forall (TA4 : boxed (sclr (al_t L) 4096)),
      forall (TA5 : boxed (iclr (al_t L) 4096)),
      forall (PIMG : (addr! AIMG_HI) <= al_ptr_array L),
      forall (PA1 : al_ptr_array L mod 4096 = 0),
      forall (PA2 : 4096 <= al_ptr_array L),
      forall (PA3 : al_ptr_array L + 8388608 <= ATOP),
      forall (PA4 : boxed (sclr (al_ptr_array L) 8388608)),
      forall (PA5 : boxed (iclr (al_ptr_array L) 8388608)),
      forall (LPLm : length (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) = length order),
      forall (lmb lms ln : Z),
      forall (NLc : nth_error order (Init.Nat.pred (length order)) = Some (CSec lmb lms ln)),
      forall (INl : In (CSec lmb lms ln) cs),
      forall (WFl : sec_wf1 L (CSec lmb lms ln)),
      forall (L1 : lmb mod 4096 = 0),
      forall (L2 : boxed (ablk lmb (lmb + lms))),
      forall (L3 : lmb + lms <= ATOP),
      forall (L4 : lms = sec_map_size ln),
      forall (L5 : 64512 < ln <= AREQMAX),
      forall (L6 : is_primary ln = false),
      forall (LRSR : ln <= rounded_size ln <= ln + 7),
      forall (LNSE : needed_size ln = rounded_size ln + 4096),
      forall (LMS : needed_size ln + 4096 <= lms <= needed_size ln + 8191),
      forall (LGM : (addr! AIMG_HI) <= lmb),
      forall (LMR : 0 <= lmb + 24 < 2 ^ 64),
      forall (RLM : rng RNG lmb lms),
      forall (LST : boxed (lmb + lms <= al_t L ∨ al_t L + 4096 <= lmb)),
      forall (LSC : boxed (lmb + lms <= al_ctx L ∨ al_ctx L + 65536 <= lmb)),
      forall (LSP : boxed (lmb + lms <= al_ptr_array L ∨ al_ptr_array L + 8388608 <= lmb)),
      forall (DL : boxed (lmb = mb ∨ lmb + lms <= mb ∨ mb + ms <= lmb)),
      forall (EVL : nth (Z.to_nat (a_nsec st - 1)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 lmb),
      forall (lidx : Z),
      forall (LH : rw_cells asegs m0 (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln)); C8 (Z_to_bv 64 lidx)]),
      forall (bsj : list byte),
      forall (SA : u64arr asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) (words_of_bytes bsj)),
      forall (SAL : length (words_of_bytes bsj) = 4%nat),
      forall (bsj2 : list byte),
      forall (SA2 : u64arr asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) (words_of_bytes bsj2)),
      forall (SA2L : length (words_of_bytes bsj2) = 64%nat),
      forall (P1 : rw_cells asegs m0 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (P2 : rw_cells asegs m0 (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)]),
      forall (P3 : rt_real_mem m0),
      forall (P4 : rw_cells asegs m0 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
      forall (P5 : rw_cells asegs m0 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
      forall (P6 : rw_cells asegs m0 AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]),
      forall (P7 : rw_cells asegs m0 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)) [C8 (Z_to_bv 64 18446744073709551615)]),
      forall (Q1 : rw_cells asegs m0 (addr! (AddrAU.d_stdout + 0xe0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)]),
      forall (Q2 : rw_cells asegs m0 AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]),
      forall (Q3 : rw_cells asegs m0 (addr! (AddrAU.d_stdout + 0xf0)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
      forall (Q4 : rw_cells asegs m0 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)]),
      forall (Q5 : rw_cells asegs m0 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)]),
      forall (TIc : rw_cells asegs m0 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
      forall (TKc : rw_cells asegs m0 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
      forall (T88 : rw_cells asegs m0 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
      forall (TSD : rw_cells asegs m0 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]),
      forall (CTc : boxed (rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])),
      forall (M3a : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 (al_space_beg L))]),
      forall (M3b : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x28)) [C4 (Z_to_bv 64 4294967295)]),
      forall (M3c : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]),
      forall (M3d : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x38)) [C1 (Z_to_bv 8 0)]),
      forall (CIMG : (addr! AIMG_HI) <= al_ctx L),
      forall (CA1 : al_ctx L mod 4096 = 0),
      forall (CA2 : 4096 <= al_ctx L),
      forall (CA3 : al_ctx L + 65536 <= ATOP),
      forall (CA4 : boxed (sclr (al_ctx L) 65536)),
      forall (CA5 : boxed (iclr (al_ctx L) 65536)),
      forall (SHL : (addr! AIMG_HI) <= shad mb),
      forall (SHL2 : 2147450880 <= shad mb),
      forall (SHN : 0 <= shlen ms),
      forall (SHB : shad mb + shlen ms <= 17594333495296),
      forall (sjunk : list byte),
      forall (SJL : length sjunk = Z.to_nat (shlen ms)),
      forall (SHC : boxed (rw_cells asegs m (shad mb) [CB (Z.to_nat (shlen ms)) sjunk])),
      forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
      forall (MU0 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (al_t L + 2800, al_t L + 3168); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m m0),
      forall (MU5 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m m0),
      forall (WM0 : wmono asegs m m0),
      forall (MU6 : munch [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728); (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (lmb + 16, lmb + 32)] m m0),
      forall (ST : stk asegs m0 lo (bv_unsigned sp + -32)),
      forall (junk : list byte),
      forall (FR : rw_cells asegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (K0 : Z.land 4095 (mb + 4096) = 0),
      forall (AMOL : amo_aligned AW (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8))) = true),
      forall (LK4 : rw_cells asegs m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)]),
      forall (EV : nth (Z.to_nat (Z.of_nat i)) (map (λ c0 : achunk, Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 mb),
      forall (K1 : mb = mb),
      forall (K2 : Z.of_nat i < a_nsec st),
      evtF asegs RNG (λ ms' : machine_state, implS asegs RNG (aembed ATOP (large_dealloc st mb ms k)) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 (al_ptr_array L))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2b0)))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some (Z_to_bv 64 0)) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (Z.of_nat i))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)))) TEmpty) (Some (Z_to_bv 64 mb)) (TNode TEmpty (Some s8) TEmpty)) (Some (Z_to_bv 64 ATP)) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (al_ptr_array L + 8 * Z.of_nat i))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)))) (TNode TEmpty (Some s10) TEmpty)) (Some (Z_to_bv 64 0)) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (a_nsec st))) (TNode TEmpty (Some t5) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv + 0x7c))) fc None m0 (seg_rom asegs)).
  Proof.
    intros RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO m0 MI ARL NTH WFS ARC INST PZ SHZ AINS SSEP s16 s24 S16c M3 USJ LSJ RIMG RSTK RMB RSH RPA RS16 RTT RCX RSC KONT ALO WP WR WL WB WF1 WD PERM UPA JPA ACH INch WFc H1a H1b HJ HW I32 I48 I64 I72 I112 I984 I40 I56 IP srt ISRT IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lmb lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR RLM LST LSC LSP DL EVL lidx LH bsj SA SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SHC SPR MU0 MU5 WM0 MU6 ST junk FR K0 AMOL LK4 EV K1 K2.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    (* the swap-remove *)
    step.                                        (* sll a6,a4,3 *)
    setreg 16 (Z_to_bv 64 (8 * a_nsec st)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
    step.                                        (* ld a7,8(s0): map_size *)
    step.                                        (* add a5,a6,a5 *)
    aload SA 1 ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) + 8 * 1).        (* ld a6,80(a0) *)
    aload SA 2 ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) + 8 * 2).        (* ld t0,88(a0) *)
    step.                                        (* add a4,a4,-1 *)
    move RPA at bottom.   (*               (   , proof only): solve_accs tries the rng facts newest first; the array's goes first *)
    aload UPA (a_nsec st - 1) (al_ptr_array L + 8 * (a_nsec st - 1)).   (* ld a5,-8(a5): the last entry *)
    rewrite EVL.
    step. step.                                  (* add a6,a6,1; sub t0,t0,a7 *)
    step.                                        (* sd a4,56(a0): n_chunks - 1 *)
    step.                                        (* sb zero,64(a0): chunks_sorted_ := 0 *)
    astore SA 1. astore SA 2.                    (* sd a6,80(a0); sd t0,88(a0) *)
    step. step.                                  (* add a4,a1,16; neg a6,a7 *)
    (* the header cells cross the array store boxed (their separations from the array are disjunctions) *)
    box H1a. box LH.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(al_ptr_array L + 8 * Z.of_nat i, al_ptr_array L + 8 * Z.of_nat i + 8)] mm) as MU7;
      pose proof (wmono_refl asegs mm) as WM7 end.
    astoreZ UPA (Z.of_nat i).                    (* sd a5,0(a2): the last entry takes the chunk's place *)
    unbox H1a. unbox LH.
    trc MU7 WM7 H1a ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox SCL; destruct SCL as (_ & _ & _ & SCP & _);
                          clear - SCP NPOS LORD WB WR MSR NSE RSR G5; lia).
    trc MU7 WM7 LH ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox LSP;
                         clear - LSP NPOS LORD WB WR LMS LNSE LRSR L5; lia).
    clear MU7 WM7.
    (* the moved entry's index word; the chunk's own header and the array cross it boxed *)
    box H1a. box UPA.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(lmb + 24, lmb + 32)] mm) as MU7; pose proof (wmono_refl asegs mm) as WM7 end.
    apply (rw_cells_app _ _ (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln))] [C8 (Z_to_bv 64 lidx)]) in LH.
    destruct LH as (LH16 & LH24).
    replace (lmb + 16 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (needed_size ln))])) with (lmb + 24) in LH24 by (cbn; lia).
    apply u64arr_of_C8 in LH24. astore LH24 0.      (* sd a3,24(a5): its index word *)
    cbn [upd Z.to_nat] in LH24. apply C8_of_u64arr in LH24.
    unbox H1a. unbox UPA.
    trc MU7 WM7 H1a ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox DL;
                          clear - DL LMS LNSE LRSR L5 MSR NSE RSR G5; lia).
    lazymatch type of UPA with u64arr _ _ ?A ?ws =>
      assert (UPA' : u64arr asegs _ A ws)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact UPA| exact MU7| exact WM7|]; rewrite ?upd_length, LPLm; cbn [disjoint_from];
            unbox LSP; clear - LSP LORD WB WR LMS LNSE LRSR L5; lia) end.
    clear UPA MU7 WM7. rename UPA' into UPA.
    (* the combined stats' two counters, the unlock *)
    let a := getreg 14 in assert (AMOS1 : amo_aligned AD a = true) by (apply amo_alignedD_intro; lia).
    amo_stepA AMOS1.                             (* amoadd.d zero,a6,(a4): S + 16 *)
    step.                                        (* ld a2,8(s0): map_size *)
    step. step.                                  (* add a1,a1,24; neg a2,a2 *)
    let a := getreg 11 in assert (AMOS2 : amo_aligned AD a = true) by (apply amo_alignedD_intro; lia).
    amo_stepA AMOS2.                             (* amoadd.d zero,a2,(a1): S + 24 *)
    step.                                        (* fence rw,w *)
    step.                                        (* sb zero,616(a0): the lock dropped *)
    step. step.                                  (* ld s1,0(s0); ld s2,8(s0): map_beg, map_size *)
    step. step. step.                            (* mv a0,s1; mv a1,s2; li a2,0 *)
    (* PoisonShadow(map_beg, map_size, 0): the heap cells cross it boxed (their separation from the shadow goes
       through ablk / sclr disjunctions), MUp records the call's footprint for them *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (PCm : F_apoison.poison_cells mm) by exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 P7))))));
      pose proof (munch_refl [(bv_unsigned sp - 32 - 64, bv_unsigned sp - 32); (shad mb, shad mb + shlen ms)] mm) as MUp;
      pose proof (wmono_refl asegs mm) as WMp end.
    box H1a. box LH16. box LH24. box UPA.
    unbox SHC. trc MU6 WM0 SHC ltac:(cbn [disjoint_from cells_size csize Nat.add]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia;
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unbox PA4; unbox L2; unfold sclr, ablk, KLS, ASHOFF, AIMG_HI in *; rewrite shlen_div in SHN |- *;
      clear - PA4 L2 GM G3 ATLO ATHI CEIL LO MSR NSE RSR G5 WR WB LMS LNSE LRSR L5; Z.div_mod_to_equations; lia).
    clear MU6.
    step.                                        (* jal PoisonShadow *)
    call_sp (F_apoison0.poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               mb ms (shlen ms) 0 lo sjunk).
    all: try (lazymatch goal with
      | |- stk _ _ _ _ => match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end
      | |- mem_inv _ _ => assumption
      | |- F_apoison.poison_cells _ => exact PCm
      | |- @eq word _ _ => reflexivity
      | |- rw_cells _ _ _ _ => exact SHC
      | |- rng _ AddrAU.img_lo _ => exact RIMG
      | |- rng _ _ _ => first [assumption | solve_rng]
      | |- ATOP <= _ => exact CEIL
      | |- ablk _ _ => unboxed G2
      | |- _ = 0 -> _ => intros _; rewrite shlen_div; clear - G3 GM ATHI MSR NSE RSR G5; Z.div_mod_to_equations; lia
      | |- shlen _ = _ => reflexivity
      | |- _ mod 8 = 0 => first [clear - G1; Z.div_mod_to_equations; lia | clear - MSM; Z.div_mod_to_equations; lia]
      | |- 0 <= _ < _ => lia
      | |- 0 < _ => clear - MSR NSE RSR G5; lia
      | |- _ <= _ => first [clear - LO; lia | clear - G3 ATHI; lia]
      end).
    (* back from PoisonShadow: the chunk's shadow is zero; the boxed heap cells move across MUp *)
    match goal with H : rw_cells asegs _ (shad mb) [CB _ (repeat _ _)] |- _ => rename H into PSZ end.
    try clear ST.
    match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    try rename MI0 into MI.
    unbox H1a. unbox LH16. unbox LH24. unbox UPA.
    trc MUp WMp H1a ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox G2; unfold ablk, KLS, AIMG_HI in G2;
      clear - G2 SHL2 SHB G3 MSR NSE RSR G5 CEIL LO; lia).
    trc MUp WMp LH16 ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox L2; unfold ablk, KLS, AIMG_HI in L2;
      clear - L2 SHL2 SHB L3 LMS LNSE LRSR L5 CEIL LO; lia).
    trc MUp WMp LH24 ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox L2; unfold ablk, KLS, AIMG_HI in L2;
      clear - L2 SHL2 SHB L3 LMS LNSE LRSR L5 CEIL LO; lia).
    lazymatch type of UPA with u64arr _ _ ?A ?ws =>
      assert (UPA' : u64arr asegs _ A ws)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact UPA| exact MUp| exact WMp|]; rewrite ?upd_length, LPLm; cbn [disjoint_from];
            unbox PA4; unfold sclr, KLS in PA4; clear - PA4 PA3 SHL2 SHB CEIL LO LORD WB WR; lia) end.
    clear UPA MUp WMp. rename UPA' into UPA.
    { exact (lda_cut2 RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO bsj m0 lmb m1 s16 s24 m3 ARL NTH WFS ARC INST PZ SHZ AINS SSEP M3 USJ LSJ RIMG RSTK RMB RSH RPA RS16 RTT RCX RSC KONT ALO WP WR WL WB WF1 WD PERM JPA ACH INch WFc HJ x14 HW I32 I48 I64 I72 I984 I40 I56 IP srt IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR RLM LST LSC LSP DL EVL lidx SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SPR MU0 MU5 WM0 junk FR K0 AMOL EV K1 K2 I112 ISRT SA AMOS1 AMOS2 S16c LK4 PCm x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 MI ST PSZ H1a LH16 LH24 UPA). }
  Qed.

  Lemma lda_spec : ARecycleS.lda_stmtA.
  Proof.
    unfold ARecycleS.lda_stmtA. intros until sj. cbv zeta.
    intros SEQ ST CEIL LO MI ARL TP E0 E1 E2 NTH WFS ARC INST PZ SHZ AINS S16 SSEP M3 USJ LSJ RIMG RSTK RMB RSH RPA RS16 RTT
      RCX RSC KONT.
    subst a0 a1 a2 tp S. unfold ARecycleS.LDA_STK in LO.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
    pose proof ARC as (PERM & UPA & JPA & ACH).
    assert (INch : In (CSec mb ms n) cs) by (eapply Permutation_in; [exact PERM| eapply nth_error_In; exact NTH]).
    assert (WFc : sec_wf1 L (CSec mb ms n)) by (rewrite Forall_forall in WF1; apply WF1; exact INch).
    pose proof (ACH i (CSec mb ms n) NTH) as CHc. rewrite Nat.eqb_refl in CHc. cbn [ARecycleS.asec_chunk_rc] in CHc.
    destruct CHc as (H1 & HJ & HW).
    pose proof AINS as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56).
    pose proof INST as (IP & (srt & ISRT) & IJ1 & IJ2 & ILK & IJ3).
    (*               (r2 port, proof only): ASec's asec_inst names its cells as relabel sums (instance + off); the stepper
       finds a cell by the one numeral it computes, so each address is put in numeral form (convertible) *)
    numaddr IP. numaddr ISRT. numaddr IJ1. numaddr IJ2. numaddr ILK. numaddr IJ3.
    pose proof WFc as WFc0. cbn [sec_wf1] in WFc0. destruct WFc0 as (G1 & G2 & G3 & G4 & G5 & G6 & SCL).
    pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
    assert (GM : (addr! AIMG_HI) <= mb) by (unfold ablk, AIMG_HI, KLS in G2; lia).   (*               RETARGET: the image top; 11-15 had its numeral *)
    assert (LORD : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PERM); exact WL).
    assert (NPOS : (i < length order)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
    pose proof (lock_cells _ I680 ILK) as LK4.
    pose proof (ao_t _ ALO) as (TA1 & TA2 & TA3 & TA4 & TA5). box TA4. box TA5.
    pose proof (aobj_img _ _ (ao_ptr _ ALO) ltac:(lia)) as PIMG.
    pose proof (ao_ptr _ ALO) as (PA1 & PA2 & PA3 & PA4 & PA5). box PA4. box PA5.
    assert (LPLm : length (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) = length order) by apply length_map.
    (* the array's last entry CSec lmb lms ln: the chunk itself, or another chunk whose index word W8 rewrites *)
    assert (NL : exists lc, nth_error order (pred (length order)) = Some lc)
      by (destruct (nth_error order (pred (length order))) eqn:E; [eauto| apply nth_error_None in E; lia]).
    destruct NL as (lc & NLc).
    assert (INl : In lc cs) by (eapply Permutation_in; [exact PERM| eapply nth_error_In; exact NLc]).
    assert (WFl : sec_wf1 L lc) by (rewrite Forall_forall in WF1; apply WF1; exact INl).
    destruct lc as [lc1 ln1| lmb lms ln]; [cbn in WFl; contradiction|].
    pose proof WFl as WFl0. cbn [sec_wf1] in WFl0. destruct WFl0 as (L1 & L2 & L3 & L4 & L5 & L6 & LSCL).
    pose proof (sec_facts ln ltac:(lia) L6) as (_ & _ & _ & LRSR & _ & LNSE & _ & LMS & _). rewrite <- L4 in LMS.
    assert (LGM : (addr! AIMG_HI) <= lmb) by (unfold ablk, AIMG_HI, KLS in L2; lia).   (*               RETARGET: the image top *)
    assert (LMR : 0 <= lmb + 24 < 2^64) by lia.
    pose proof RSC as RSC0. unfold RSEC in RSC0. rewrite Forall_forall in RSC0. destruct (RSC0 _ INl) as (RLM & _). clear RSC0. cbn [sec_mb sec_ms] in RLM.
    pose proof LSCL as (LST & LSC & _ & LSP & _). clear LSCL.
    assert (DL : lmb = mb \/ lmb + lms <= mb \/ mb + ms <= lmb).
    { destruct (Z.eq_dec lmb mb) as [E|NE]; [left; exact E| right].
      destruct WD as [_ PW]. assert (NEC : CSec mb ms n <> CSec lmb lms ln) by (intros EC; injection EC; intros; subst; contradiction).
      pose proof (PW _ _ INch INl NEC) as D. cbn [sec_mb sec_ms] in D. lia. }
    assert (EVL : nth (Z.to_nat (a_nsec st - 1)) (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0)
                  = Z_to_bv 64 lmb)
      by (replace (Z.to_nat (a_nsec st - 1)) with (pred (length order)) by lia;
          erewrite nth_error_nth; [reflexivity| rewrite nth_error_map, NLc; reflexivity]).
    (* the chunk's header in two halves: [map_beg; map_size] (read again below) and [needed; idx] *)
    apply hdr_split in H1. destruct H1 as (H1a & H1b).
    (* the last entry's index word, as cells (the chunk's own when it is the last entry) *)
    assert (LH : exists lidx, rw_cells asegs m (lmb + 16) [C8 (Z_to_bv 64 (needed_size ln)); C8 (Z_to_bv 64 lidx)]).
    { destruct (Nat.eq_dec i (pred (length order))) as [EI | NEI].
      - rewrite <- EI, NTH in NLc. injection NLc as <- <- <-. exists (Z.of_nat i). exact H1b.
      - pose proof (ACH _ _ NLc) as CHl.
        rewrite (proj2 (Nat.eqb_neq _ _) (fun E => NEI (eq_sym E))) in CHl.
        destruct CHl as (lvl & _ & CHl). cbn [asec_chunk] in CHl. destruct CHl as (LH0 & _).
        apply hdr_split in LH0. exists (Z.of_nat (pred (length order))). exact (proj2 LH0). }
    destruct LH as (lidx & LH).
    (* the allocator's stats words (junk in asec_inst) and the combined stats' counters *)
    pose proof IJ1 as (bsj & SA). change (Z.to_nat 32) with (8 * 4)%nat in SA.
    apply u64arr_of_CB in SA. destruct SA as (SA & SAL).
    pose proof IJ2 as (bsj2 & SA2). change (Z.to_nat 512) with (8 * 64)%nat in SA2.
    apply u64arr_of_CB in SA2. destruct SA2 as (SA2 & SA2L).
    destruct S16 as (s16 & s24 & S16c).
    (* m3_cells' cells, carried as cells (PoisonShadow, MemToShadow, the thread's stats, UnmapOrDie read them) *)
    pose proof M3 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7) & (Q1 & Q2 & Q3 & Q4 & Q5) & TIc & TKc & T88 & TSD & CTc
                      & M3a & M3b & M3c & M3d).
    pose proof (aobj_img _ _ (ao_ctx _ ALO) ltac:(lia)) as CIMG.
    pose proof (ao_ctx _ ALO) as (CA1 & CA2 & CA3 & CA4 & CA5). box CA4. box CA5.
    (* the chunk's shadow, as junk cells for PoisonShadow *)
    assert (SHL : AddrAU.img_hi <= shad mb) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unfold ASHOFF; clear - GM; Z.div_mod_to_equations; lia).
    assert (SHL2 : 2147450880 <= shad mb) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unfold ASHOFF; clear - GM; Z.div_mod_to_equations; lia).
    assert (SHN : 0 <= shlen ms) by (rewrite shlen_div; clear - MSR NSE RSR G5; Z.div_mod_to_equations; lia).
    assert (SHB : shad mb + shlen ms <= 17594333495296)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; unfold ASHOFF; clear - G3 GM ATHI MSR NSE RSR G5; Z.div_mod_to_equations; lia).
    destruct (rw_cells_of_wr_at asegs _ _ _ HW (no_image_asan _ _ SHL) SHN) as (sjunk & SJL & SHC). box SHC.
    box G2. box SCL. box L2. box DL. box LST. box LSC. box LSP. box SSEP. box USJ. box CTc.
    unfold AINSTANCE, AIMG_HI, ATP88, ATSD in *.
    norm_addr I32. norm_addr I48. norm_addr I64. norm_addr I72. norm_addr I112. norm_addr I680. norm_addr I984.
    norm_addr I40. norm_addr I56. norm_addr LK4. norm_addr S16c.
    word_range sp SPR.
    iprefix.
    (* W8's footprint, explicit (lda_W with the moved entry's index word for sec_hdr_W), and the same without the
       thread's stats (USJ is framed from m through it) *)
    pose proof (munch_refl [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728);
                            (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (al_t L + 2800, al_t L + 3168);
                            (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m) as MU0.
    pose proof (munch_refl [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728);
                            (al_ptr_array L, al_ptr_array L + 8 * a_nsec st);
                            (lmb + 16, lmb + 32); (mb, mb + ms); (shad mb, shad mb + shlen ms)] m) as MU5.
    pose proof (wmono_refl asegs m) as WM0.
    (* what changes before PoisonShadow, without the shadow: SHC is framed from m through it at the call *)
    pose proof (munch_refl [(bv_unsigned sp - 2048, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE, AddrAU.d__ZN6__asanL8instanceE + 728);
                            (al_ptr_array L, al_ptr_array L + 8 * a_nsec st); (lmb + 16, lmb + 32)] m) as MU6.
    carve_frame 32%nat ST.
    step. step. step. step. step.                (* add sp,-32; sd ra / s0 / s1 / s2 *)                            
    step.                                        (* ld a4,0(a0): the page size *)
    step. step.                                  (* add a3,a4,-1; and a3,a3,a2 *)
    step. if_cases K0; zify_cond K0.                                         (* bnez a3: p page-aligned *)
    { exfalso. change 4095 with (Z.ones 12) in K0. rewrite Z.land_comm, Z.land_ones in K0 by lia. apply K0.
      clear - G1. change (2^12) with 4096. Z.div_mod_to_equations. lia. }
    step. step. step. step.                      (* add a3,a0,616; li a5,255; and a6,a3,-4; li a7,1 *)
    (* the spin lock: byte 0 of the word 0 -> 1 *)
    apply (rw_hdr_to_C4 _ _ 0 0 _ ltac:(lia) ltac:(lia)) in LK4.
    let a := getreg 16 in assert (AMOL : amo_aligned AW a = true) by (apply amo_alignedW_intro; lia).
    amo_stepA AMOL.                              (* lr.w.aq t0,(a6) *)
    rewrite ?sx32_lit by lia.
    zstep. zstep. zstep. zstep.                  (* mv t1,a7; xor; and; xor *)
    amo_stepA AMOL.                              (* sc.w t1,t1,(a6) *)
    step. if_lit.                                (* bnez t1 *)
    change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in LK4.
    apply (rw_C4_to_hdr _ _ 1 0 _ ltac:(lia) ltac:(lia)) in LK4.
    zstep.                                       (* zext.b a5,t0 *)
    step.                                        (* sub s0,a2,a4: the header *)
    setreg 8 (Z_to_bv 64 mb) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
    step. if_lit.                                (* bnez a5: the lock was free *)
    (* the CHECKs: chunks_[idx] == h, idx < n_chunks *)
    step.                                        (* ld a3,24(s0): the header's index *)
    step.                                        (* ld a5,8(a0): the array *)
    step.                                        (* sll a2,a3,3 *)
    setreg 12 (Z_to_bv 64 (8 * Z.of_nat i)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
    step.                                        (* add a2,a5,a2 *)
    assert (EV : nth (Z.to_nat (Z.of_nat i)) (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) (Z_to_bv 64 0) = Z_to_bv 64 mb)
      by (rewrite Nat2Z.id; erewrite nth_error_nth; [reflexivity| rewrite nth_error_map, NTH; reflexivity]).
    aload UPA (Z.of_nat i) (al_ptr_array L + 8 * Z.of_nat i).   (* ld a4,0(a2) *)
    rewrite EV.
    step; if_cases K1; zify_cond K1; [exfalso; lia|].            (* bne a4,s0 *)
    step.                                        (* ld a4,56(a0): n_chunks *)
    step; if_cases K2; zify_cond K2; [exfalso; lia|].            (* bgeu a3,a4 *)
    { exact (lda_cut1 RNG R k Q ra sp gp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st cs order i mb ms n lo sj CEIL LO m0 MI ARL NTH WFS ARC INST PZ SHZ AINS SSEP s16 s24 S16c M3 USJ LSJ RIMG RSTK RMB RSH RPA RS16 RTT RCX RSC KONT ALO WP WR WL WB WF1 WD PERM UPA JPA ACH INch WFc H1a H1b HJ HW I32 I48 I64 I72 I112 I984 I40 I56 IP srt ISRT IJ1 IJ2 IJ3 G1 G2 G3 G4 G5 G6 SCL RSE RSR NSE MSR MSM GM LORD NPOS TA1 TA2 TA3 TA4 TA5 PIMG PA1 PA2 PA3 PA4 PA5 LPLm lmb lms ln NLc INl WFl L1 L2 L3 L4 L5 L6 LRSR LNSE LMS LGM LMR RLM LST LSC LSP DL EVL lidx LH bsj SA SAL bsj2 SA2 SA2L P1 P2 P3 P4 P5 P6 P7 Q1 Q2 Q3 Q4 Q5 TIc TKc T88 TSD CTc M3a M3b M3c M3d CIMG CA1 CA2 CA3 CA4 CA5 SHL SHL2 SHN SHB sjunk SJL SHC SPR MU0 MU5 WM0 MU6 ST junk FR K0 AMOL LK4 EV K1 K2). }
  Qed.
End W8.

End CANSEC1.
