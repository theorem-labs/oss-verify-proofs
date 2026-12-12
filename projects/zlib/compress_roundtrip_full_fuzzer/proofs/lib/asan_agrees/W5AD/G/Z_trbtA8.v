(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_trbtA8.v md5                                 ; global table               (2 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA8.v md5                                  *)
(* w5a-carry (            ): A/Z_trbtA8.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 RefBuildTree4 GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition l4A_down_post (L : dlay) (T N HL HM node1 : Z) (HPf DP : arr)
    (sp x8 x9 x20 x24 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x10 x14 x16 x17 x19 x21 x22 x23 x25 x31 pcx m',
    ms' = MS (al4R L T HL node1 x1 sp x5 x8 x9 x10 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (W4 L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u32arr asegs m' (dl_As L + 3008) (av32 HPf 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ arr_len HPf = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HPf i < N)
    /\ ((pcx = BT_L4 /\ 2 <= HL) \/ (pcx = ZA_BT_PARTB /\ HL < 2)).

Section L4D.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma l4A_down : forall (s : deflate_state) (t : tree_id) (T N HL HM node : Z) (FC DL HP3 DP BC : arr) (OL SL MC : Z) (m0 : mem)
    (x1 sp x8 x9 x10 x16 x17 x19 x20 x21 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr asegs m (dl_As L + 3008) (av32 HP3 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (W4 L) m0 T FC DL N -> mem_inv asegs m -> munch (W4 L) m0 m -> wmono asegs m0 m ->
  (forall m', munch (W4 L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP3 = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP3 i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= HL < 573 -> 0 <= node < N -> arr_get HP3 1 = node -> node + 1 < 2^31 ->
  evt asegs (l4A_down_post L T N HL HM (node + 1) (ds_heap (pqdownheap (bt_upd s t FC DL HP3 HL HM DP BC OL SL MC) t 1)) DP sp x8 x9 x20 (wz (dl_As L + 5304)) (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) gp tp F fc m0)
      (MS (mkR x1 sp gp tp (wz (Z.shiftr (dl_As L + 5308 + node) 3 + SHB)) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (dl_As L + 5308)) x8 x9 x10 (wz (dl_As L + 5300)) (wz 1) (wz (dl_As L + 3012))
               (wz (T + node * 4)) (wz (dl_As L + 5308 + node)) x16 x17 (wz T) x19 x20 x21 (wz (Z.shiftr (T + node * 4) 3 + SHB)) x23 (wz (dl_As L + 5304)) x25
               (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz node) (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31) F (wz L4_TEST) fc None m (seg_rom asegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA GC RDT MI MU WM AM RT1 RT2 RN LHP PQ RFC RDP RHL Rnode E1 Rn1.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP3 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  unfold L4_TEST. zs2. zstep.
  zstep. br_cases K.
  -
    zstep. zstep.
    assert (SUB : sub_fp (Wpq L) (W4 L)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (AM2 : forall m', munch (Wpq L) mc m' -> wmono asegs mc m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (apq3_loop RT AF Σ L LAY INs 32 s t T N HL HM node FC DL DP BC OL SL MC
              (pqdownheap_loop 32 (bt_upd s t FC DL HP3 HL HM DP BC OL SL MC) t node 1 2) mc HP3 1 2 1 _)
    end.
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| exact SUB]. }
    1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM2. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
    1:{ exact LHP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rnode. }
    1:{ unfold fuel_ok. change (2 ^ Z.of_nat 32) with 4294967296. lia. } 1:{ reflexivity. }
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      lazymatch ma with m0 => fail | _ =>
        pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF; clear MUc WMc AM2 end end.
    clear MU WM MI HPA. rename MUF into MU. rename WMF into WM.
    match goal with E : pqdownheap_loop _ _ _ _ _ _ = (bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, ?kk), H : u32arr asegs ?mm _ (av32 ?hp 573), HD : u8arr asegs ?mm _ (av8 DP 573),
                     HG : rw_cells asegs ?mm (dl_As L + 5300) _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (EH : ds_heap (pqdownheap (bt_upd s t FC DL HP3 HL HM DP BC OL SL MC) t 1) = arr_set hp kk node)
        by (rewrite <- E1; apply pqdownheap_heap; rewrite E1; exact E);
      rename H into HPB; rename HD into DPB; rename HG into GCB; rename HL' into LHPB; rename HQ into PQB; pose proof (av32_zlength hp 573 ltac:(lia)) as L32b;
      set (HPb := hp) in *; set (kf := kk) in * end.
    unfold apqR3, PQ3_STORE.
    h32_store HPB HPb 573 (dl_As L + 3008) kf node ltac:(reflexivity).
    zstep. sl. zs2. zs2.
    zstep. br_cases K2; [|exfalso; lia].
    apply evt_done. unfold l4A_down_post, al4R. rewrite EH. do 14 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPB|]. split; [exact DPB|]. split; [exact GCB|].
    split; [rewrite arr_len_set; exact LHPB|]. split; [|left; split; [reflexivity| lia]].
    intros i Hi. destruct (Z.eq_dec kf i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rnode| rewrite arr_get_set_other by exact NE; apply PQB; exact Hi].
  -
    assert (EH : ds_heap (pqdownheap (bt_upd s t FC DL HP3 HL HM DP BC OL SL MC) t 1) = arr_set HP3 1 node).
    { rewrite <- E1. apply pqdownheap_heap. apply pq_out. rewrite bt_heap_len. lia. }
    zstep. zstep. shl_norm. zstep. ck3. zstep. if_true.
    unfold PQ3_STORE.
    h32_store HPA HP3 573 (dl_As L + 3008) 1 node ltac:(reflexivity).
    zstep. sl. zs2. zs2. zstep. br_cases K2; [exfalso; lia|]. zstep.
    apply evt_done. unfold l4A_down_post, al4R. rewrite EH. do 14 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
    split; [rewrite arr_len_set; exact LHP|]. split; [|right; split; [reflexivity| lia]].
    intros i Hi. replace i with 1 by lia. rewrite arr_get_set_same by lia. exact Rnode.
Qed.
End L4D.
