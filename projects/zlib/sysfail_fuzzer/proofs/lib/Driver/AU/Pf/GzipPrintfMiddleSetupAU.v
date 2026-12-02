(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem MState Cells Frame Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzStateAU GzCallAU GzCallInstSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfMiddleInputsAU GzipPrintfNormalizeAU GzipPrintfPrepareBufferAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation byte_zero := (Z_to_bv 8 0).
Local Notation mem := (word -> option byte).
Local Notation table d bs := (bmapA (DState.d_blocks d) bs).

Lemma shadow_index a n x : a <= x < a+n ->
  0 <= shadow_of x - shadow_of a < Z.of_nat (nshz a n).
Proof.
  intros within. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_range R a n x : a <= x < a+n -> rng R (shadow_of a) (Z.of_nat (nshz a n)) ->
  rng R (shadow_of x) 1.
Proof. intros within span. pose proof (shadow_index _ _ _ within). eapply rng_sub; [exact span|lia|lia]. Qed.

Lemma state_shadow m p x : gz_blkA m p -> p <= x < p+248 -> bytes_at psegsAUS m (shadow_of x) [byte_zero].
Proof.
  intros [_ [clean _]] inside. pose proof (shadow_index p 248 x inside) as bounds.
  destruct clean as (base & top & bytes). rewrite repeat_length in top.
  split; [lia|]. split; [cbn;lia|]. intros i ib. cbn in ib. assert (i=0%nat) by lia. subst i.
  specialize (bytes (Z.to_nat (shadow_of x - shadow_of p)) ltac:(rewrite repeat_length; lia)).
  rewrite nth_error_repeat in bytes by lia.
  replace (shadow_of x + Z.of_nat 0) with (shadow_of p + Z.of_nat (Z.to_nat (shadow_of x-shadow_of p))) by lia.
  exact bytes.
Qed.

Local Lemma read_single m a b : bytes_at psegsAUS m a [b] -> ov_read_bytes psegsAUS m (wa a) 1 = Some [b].
Proof. intros cells. replace a with (a+Z.of_nat 0) at 1 by lia. exact (bytes_at_ov_read _ _ _ _ 0 1 cells ltac:(cbn;lia)). Qed.

Section Setup.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable R : footprint.
Variable Q : machine_state -> Prop.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a6 a7 s4 s8 t3 t4 t5 t6 : word).
Variables (F : bvmap 5 word) (fc : bv 32) (m : mem) (p A VA : Z) (g : gzst).
Local Notation av := (gz_avail_in g).
Local Notation n := (gz_size g).
Definition writes (dst : Z) := [(p+136,p+144);(dst+n-1,dst+n)].
Definition start := GzipPrintfNormalizeAU.at_offset R Q ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a6 a7
  (wz VA) (wz A) s8 t3 t4 t5 t6 F fc p 0x2ec a0 a1 s4 m.
Definition at_call dst b4 b5 b6 m' := evtF psegsAUS R Q
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz n) (wz A) (wz VA) b4 b5 b6 a7
       (wz VA) (wz A) (wz (shadow_of (p+144))) (wz (p+40)) (wz dst) (wz (p+48)) s8 (wz SHB) (wz (shadow_of (p+40)))
       (wz (shadow_of (p+136))) t3 t4 t5 t6) F (wz (AddrAUS.f_gzvprintf+0x3e8)) fc None m' (seg_rom psegsAUS)).

Theorem setup gd gi L s LB lib FK d :
  GzWriteSAU.gz_whandleAU gd gi m d lib p g -> n <> 0 ->
  AMalloc_iface.AHEAP AI L R s (GzCallAU.gz_blocksA LB lib FK) m -> mem_inv psegsAUS m ->
  (forall b data k q prefix m' b4 b5 b6, let base := ab3_addr k in let off := q+av in let dst := base+q+av in
    gz_in g = Some (b,data) -> table d lib b = Some k -> 2*n <= ab3_size k ->
    (if av =? 0 then gz_set_next_in (GpBuf 0) g else g) = gz_set_next_in (GpBuf q) g ->
    gz_in_live g = (q,off) -> 0 <= q -> 0 <= av < 2^32 -> off <= n -> 8 <= n < 2^31 ->
    Z.of_nat (length data) = 2*n -> length prefix = Z.to_nat (n-1) ->
    (p+248 <= dst \/ dst+n <= p) -> rng R p 248 -> rng R dst n -> rng R (shadow_of (p+40)) 1 ->
    munch (writes dst) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (p+136) [C8 (wz (base+q))] -> rw_cells psegsAUS m' (p+40) [C4 (wz n)] ->
    bytes_at psegsAUS m' (shadow_of (p+40)) [byte_zero] -> rw_cells psegsAUS m' dst [CB (Z.to_nat n) (prefix++[byte_zero])] ->
    at_call dst b4 b5 b6 m') -> start.
Proof.
  intros handle size heap mi resume. pose proof handle as (_ & rep & _).
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (ks & self & ks_addr & ks_size) & _).
  destruct (GzipPrintfMiddleInputsAU.inputs gd gi m d lib p g handle size)
    as (b & data & k & q & prefix & last & inbuf & mapbuf & ptr & normalized & live & q0 & avrange & room & sz & len & cap
      & apart & size_cell & base_cell & next_cell & avail_cell & prefix_cell & plen & last_cell & [buffer_shadow app_buf] & state).
  set (base := ab3_addr k) in *. set (dst := base+q+av).
  replace (base+(q+av)) with dst in * by (unfold dst; lia).
  assert (listed : forall id key, table d lib id = Some key -> In (GzCallAU.to_ablockS key) (GzCallAU.gz_blocksA LB lib FK)).
  { intros id key lookup. unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right. eapply bmapA_In; eassumption. }
  pose proof (proj1 (AMalloc_iface.AI_block_bounds AI L R s _ m (GzCallAU.to_ablockS k) heap (listed _ _ mapbuf))) as base_lo.
  change (AddrAUS.img_hi <= base) in base_lo.
  assert (base0 : 0 < base) by (pose proof GzCallInstSAU.gzc_img_pos; lia).
  destruct (GzCallInstSAU.gzc_aheap_fp_lawA AI L R s _ m ks heap (listed _ _ self)) as [sr ss]. rewrite ks_addr in sr,ss.
  destruct (GzCallInstSAU.gzc_aheap_fp_lawA AI L R s _ m k heap (listed _ _ mapbuf)) as [dr ds]. fold base in dr, ds.
  assert (state_rng : rng R p 248) by (eapply rng_sub; [exact sr|lia|lia]).
  assert (dest_rng : rng R dst n) by (eapply rng_sub; [exact dr|unfold dst;lia|unfold dst;lia]).
  assert (shadow_rng : forall x, 0 <= x < 248 -> rng R (shadow_of (p+x)) 1)
    by (intros; eapply shadow_range; [|exact ss]; lia).
  assert (dest_sr : rng R (shadow_of (dst+n-1)) 1) by (eapply shadow_range; [|exact ds]; unfold dst;lia).
  pose proof state as [_ [_ app_p]].
  assert (pb : 0<=p /\ p+248<=2^47) by (unfold amem_rng, SHB, HIGHMEM_LO in app_p; lia).
  assert (bb : 0<=base /\ base+2*n<=2^47) by (unfold amem_rng, SHB, HIGHMEM_LO in app_buf; lia).
  assert (db : base <= dst /\ dst+n <= base+2*n) by (unfold dst; lia).
  destruct (shz_read psegsAUS m base (2*n) (dst+n-1) ltac:(lia) ltac:(lia) ltac:(lia) buffer_shadow ltac:(lia))
    as (sh & term_rd & term_ok).
  pose proof (shadow_apart_or p 248 base (2*n) (p+40) app_p app_buf ltac:(lia)) as field_dest.
  pose proof (shadow_apart_or base (2*n) p 248 (dst+n-1) app_buf app_p ltac:(lia)) as term_state.
  unfold start. eapply GzipPrintfNormalizeAU.normalize with (addr:=base) (saved:=GzStateP.gz_ptr_val base (gz_next_in g)) (av:=av) (n:=n).
  all: try solve [eassumption | lia | intros; apply shadow_rng; lia | intros; apply read_single; eapply state_shadow; [exact state|lia]].
  intros m1 w1 norm wm1 mi1 new_next new_size. rewrite ptr in new_next.
  assert (state1 : gz_blkA m1 p).
  { eapply gz_blkA_munch; [lia| |exact state|exact norm].
    intros shadow_addr hx. cbn [outside fst snd]. unfold amem_rng in app_p. lia. }
  assert (term_rd1 : mrd psegsAUS m1 (wa (shadow_of (dst+n-1))) = Some (Z_to_bv 8 sh)).
  { unfold mrd. rewrite norm; [exact term_rd|]. cbn [outside fst snd].
    rewrite wa_unsigned; [lia|]. unfold shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations; lia. }
  eapply GzipPrintfPrepareBufferAU.prepare with (base:=base) (next:=base+q) (av:=av) (n:=n) (sh:=sh) (prefix:=prefix) (b:=last).
  all: fold dst; try solve [eassumption |lia|unfold addr_ok in term_ok; tauto|unfold addr_ok in term_ok;lia
    |intros;apply shadow_rng;lia |intros;apply read_single; eapply state_shadow;[exact state1|lia]
    |rewrite ov_rdn, rdn_unfold, term_rd1;reflexivity].
  - eapply rw_cells_transport; [exact base_cell|exact norm|exact wm1|]. cbn [disjoint_from cells_size csize]; lia.
  - eapply rw_cells_transport; [exact prefix_cell|exact norm|exact wm1|]. cbn [disjoint_from cells_size csize]. lia.
  - eapply rw_cells_transport; [exact last_cell|exact norm|exact wm1|]. cbn [disjoint_from cells_size csize]; lia.
  - intros m2 b4 b5 b6 nul wm2 mi2 buffer. fold dst in nul, buffer. eapply (resume b data k q prefix m2 b4 b5 b6); cbv zeta; fold base dst.
    all: try solve [eassumption |apply shadow_rng;lia].
    + eapply munch_trans; unfold writes; [eapply munch_weaken; [|exact norm]|eapply munch_weaken;[|exact nul]];
        unfold sub_fp; intros changed_addr outside_x; cbn [outside fst snd] in *; tauto.
    + eapply wmono_trans; eassumption.
    + eapply rw_cells_transport; [exact new_next|exact nul|exact wm2|]. cbn [disjoint_from cells_size csize]; lia.
    + eapply rw_cells_transport; [exact new_size|exact nul|exact wm2|]. cbn [disjoint_from cells_size csize]; lia.
    + eapply bytes_at_transport; [eapply state_shadow; [exact state1|lia]|exact nul|]. cbn [disjoint_from length]; lia.
Qed.
End Setup.
