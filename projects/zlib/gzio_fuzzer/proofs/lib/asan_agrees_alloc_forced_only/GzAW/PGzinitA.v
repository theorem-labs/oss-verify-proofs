(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzKeepA WalkA KitA RtCalleesA
  GzLibContractsA GzLookKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzWriteContractsA GzDeflCallsA GzInitKitA PGzinitWA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** gz_init's malloc and free call sites are allocation sites the unwinder knows. *)
Lemma giA_site_m1 : In GZI_M1 ALLOC_RAS.
Proof. unfold GZI_M1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_m2 : In GZI_M2 ALLOC_RAS.
Proof. unfold GZI_M2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_f1 : In GZI_F1 ALLOC_RAS.
Proof. unfold GZI_F1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_f2 : In GZI_F2 ALLOC_RAS.
Proof. unfold GZI_F2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

(** A small malloc's charge (RT_iface's flat 2^27 up to 64512 bytes). *)
Lemma giA_mc_small : forall n, n <= 64512 -> mcost n = 134217728.
Proof. intros n Hn. unfold mcost. destruct (Z.leb_spec n 64512); [reflexivity| lia]. Qed.

(** "out of memory" in .rodata, as gz_error reads it (Z_MEM_ERROR: it reads only that it is one). *)
Lemma giA_oom_ro : ro_bytes asegs GZI_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold GZI_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma giA_oom_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GZI_OOM msg_out_of_memory.
Proof.
  intros m Hmi. split.
  - unfold GZI_OOM. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_out_of_memory. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variables (pc_of stack_of : gz_fn -> Z).
Variables (cpc_of cstack_of : gz_callee -> Z) (cfk_of : gz_callee -> nat).
Hypothesis Hpc : pc_of FGz_init = GZI.
Hypothesis Hpce : pc_of FGz_error = GZ_ERROR_P.
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.
Hypothesis Hcpcf : cpc_of CFree = e_free.
Hypothesis Hcpcd : cpc_of CDeflateInit2_ = DEFLATEINIT2_P.
(** 1.4: gz_init's frame is 112 bytes (`add sp,sp,-112`, 13 saves: ra, s0 .. s11; 1.3.1's was 96). *)
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGz_init /\ 112 + cstack_of CMalloc <= stack_of FGz_init
                  /\ 112 + cstack_of CFree <= stack_of FGz_init /\ 112 + cstack_of CDeflateInit2_ <= stack_of FGz_init
                  /\ 112 + stack_of FGz_error <= stack_of FGz_init.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The credit terms gz_init_stmtA names, and deflateInit2_'s charge. *)
Variables (phi : DS -> Z) (PHI0 CRD : Z).
Hypothesis HPHI0 : 0 <= PHI0.
(** gz_init takes no fake frame; its credits and live chunks are its two mallocs', deflateInit2_'s (five blocks) and
    gz_error's. *)
Hypothesis Hres : (cfk_of CDeflateInit2_ <= fk_of FGz_init)%nat /\ (fk_of FGz_error <= fk_of FGz_init)%nat
                  /\ 0 <= CRD /\ 0 <= cr_of FGz_error
                  /\ 2 * 134217728 + CRD + cr_of FGz_error <= cr_of FGz_init
                  /\ (7 + lv_of FGz_error <= lv_of FGz_init)%nat.
(** The instance laws, as in GzA/PGzlookOkA: [law_A_keep] (the memset), the owned blocks below the stack, and
    16-aligned owned blocks (deflateInit2_'s stream: [GzEnvLaws.law_owned_align]). *)
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hheap : law_heap_below addr env.
(** The callees. *)
Hypothesis MALLOCA : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FREEA : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FRESHA : gfresh_specA gops nstep.
Hypothesis MSETA : memset_icontract RT e_asan_memset.
Hypothesis DINITA : dinit2_cspecA gops addr zrd d_tin d_tout dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of
                      cfk_of phi CRD PHI0.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

(** gz_init_stmtA's result relation, at the handle [g] in state block [A]. *)
Definition giA_R (g : G) (A : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  res_w A r s' m' a0' /\ ((snd r = 0 /\ 8 <= g_size (fst r)) \/ (snd r = -1 /\ g_size (fst r) = g_size g))
  /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
  /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
  /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
  /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
  /\ g_direct (fst r) = g_direct g /\ gz_phi phi (fst r) <= PHI0.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_init.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_init <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGz_init <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGz_init) <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hs0 : g_size g = 0.
Hypothesis Hmode : g_mode g = GZ_WRITE.
Hypothesis Hain : s_ain (g_strm g) = 0.
Hypothesis Hz0 : s_z (g_strm g) = ZNone.
Hypothesis Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None.
Hypothesis Hmsgok : msg_ok g.
Hypothesis HA16 : A mod 16 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

Lemma giA_A8 : A mod 8 = 0.
Proof using HA16. clear - HA16. Z.div_mod_to_equations. lia. Qed.

(** gz_init's contract's post at this call. *)
Definition giA_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo [] [] (fun r => owned (Some (fst r))) (giA_R g A) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_init)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma giA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 112
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 112.
Proof using HAlo HgfE HfkE HlenE HcallE HartE mE sE Hres CRD lv_of cr_of fk_of AF iblocks dblocks i_tout i_tin d_tout d_tin zri zrd Hstk cfk_of cstack_of stack_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW| lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* what the handle is at the entry                                           *)
(* ------------------------------------------------------------------------- *)

Section Z.
Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd nxt' size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt' (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells asegs mE A (hd nxt 0 inp outp).
Hypothesis Hzs : rw_cells asegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr asegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr asegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells asegs mE (A + 184) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

Lemma giA_zparts : 0 < g_want g < 2 ^ 30 /\ g_want g <= 32256 /\ gz_ok g.
Proof using HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT iblocks dblocks i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _].
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw & _).
  split; [lia|]. split; [lia| exact Hgok].
Qed.

(** At size 0 the handle owns at most three blocks (its state, the path, the message). *)
Lemma giA_owned_len : (length (owned (Some g)) <= 3)%nat.
Proof using Hmsg Hz0 Hs0 HfkE Σ mE Hres CRD lv_of cr_of fk_of RT addr cfk_of.
  unfold GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hs0, Hz0.
  destruct (g_msg g) as [[p bs]|]; cbn; lia.
Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma giA_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                             (fp_of addr (gz_owned dblocks iblocks g)).
Proof using Hdisj HfkE HenvE Σ mE sE c tp sp Hheap Hres CRD lv_of cr_of fk_of RT cl_frames cl_live env cfk_of Cl St.
  pose proof Hdisj as H. change (gz_fp addr dblocks iblocks g)
    with ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)) in H.
  cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof HenvE as (HenvE0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged (GzA/PGzlookOkA's [glA_pm]). *)
Definition giA_pm (m : mem) : Prop :=
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr asegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma giA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr asegs m (addr p) bs -> u8arr asegs m' (addr p) bs) ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> P m m' (fst iv) (snd iv - fst iv)) ->
  giA_pm m -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros P m m' T HP [Hp Hm]. split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)).
    + apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1) (in_owned_path dblocks iblocks g))) as H.
      cbn [fst snd] in H. replace (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) - addr (fst (g_path g)))
        with (zlen (snd (g_path g)) + 1) in H by lia. exact H.
    + exact Hp.
  - intros p bs E. apply (T p (zlen bs + 1)).
    + apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E))) as H.
      cbn [fst snd] in H. replace (addr p + (zlen bs + 1) - addr p) with (zlen bs + 1) in H by lia. exact H.
    + exact (Hm p bs E).
Qed.

Lemma giA_pm_munch : forall m m' W, giA_pm m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (giA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma giA_pm_keeps : forall m m' K, giA_pm m -> keeps asegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros m m' K H HK HKi.
  apply (giA_pm_gen (fun _ _ a n => In (a, a + n) K) m m'); [| | exact H].
  - intros p n bs _ En Hin Hu. exact (u8arr_keeps K m m' (addr p) n bs HK Hin ltac:(lia) Hu).
  - intros [x y] Hiv. cbn [fst snd]. replace (x + (y - x)) with y by lia. exact (HKi _ Hiv).
Qed.

Lemma giA_pm_pres : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp' d n m m', giA_pm m ->
  rt_pres_ex live frames sp' d n m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
     forall x, fst iv <= x < snd iv -> aclient live frames sp' x /\ ~ (d <= x < d + n)) ->
  giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros live frames sp' d n m m' H HP HX.
  apply (giA_pm_gen (fun _ _ a k => forall x, a <= x < a + k -> aclient live frames sp' x /\ ~ (d <= x < d + n)) m m');
    [| | exact H].
  - intros p k bs _ Ek HXk Hu. apply (gk_pres_u8 live frames sp' d n m m' (addr p) bs HP); [| exact Hu].
    intros x Hx. apply HXk. lia.
  - intros [x y] Hiv z Hz. cbn [fst snd] in Hz. apply (HX _ Hiv). cbn [fst snd]. lia.
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition giO1 (pi : ptr) : list (ptr * Z) := (pi, g_want g * 2) :: owned (Some g).
Definition giO2 (pi po : ptr) : list (ptr * Z) := (po, g_want g) :: giO1 pi.

Lemma giA_in_O1 : forall pi iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (giO1 pi)).
Proof using. intros pi iv H. unfold giO1, fp_of in *. cbn [map In]. right. exact H. Qed.
Lemma giA_in_O2 : forall pi po iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (giO2 pi po)).
Proof using. intros pi po iv H. unfold giO2. unfold fp_of at 1. cbn [map In]. right. apply giA_in_O1. exact H. Qed.
(** Before deflateInit2_ the handle owns its state block, the path and at most a message. *)
Lemma giA_len_O2 : forall pi po, (length (giO2 pi po) <= 5)%nat.
Proof using Hmsg Hz0 Hs0 HfkE Σ mE Hres CRD lv_of cr_of fk_of RT addr cfk_of.
  intros pi po. unfold giO2, giO1, GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hs0, Hz0.
  destruct (g_msg g) as [[? ?]|]; cbn; lia.
Qed.
Lemma giA_self_owned : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g))).
Proof using. exact (in_gzfp_self addr dblocks iblocks g). Qed.
Lemma giA_gzo_owned : forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv (fp_of addr (owned (Some g))).
Proof using. intros iv H. exact (in_gzfp_owned addr dblocks iblocks g iv H). Qed.

(** The handle a direct write returns. *)
Definition giA_gd (pi : ptr) (bsi : list byte) : G :=
  set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g).

Lemma giA_perm_d : forall pi bsi, Z.of_nat (length bsi) = g_want g * 2 -> g_direct g <> 0 ->
  Permutation (giO1 pi) (owned (Some (giA_gd pi bsi))).
Proof using Hout0 Hs0 HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  intros pi bsi Hl Hd. pose proof giA_zparts as (Hw & _).
  unfold giO1, giA_gd, GzContracts.owned, gz_allocs.
  rewrite (gz_owned_in dblocks iblocks g pi (map bv_unsigned bsi) (g_want g) Hs0 (Hout0 Hd) ltac:(lia)).
  assert (E : zlen (map bv_unsigned bsi) = g_want g * 2) by (unfold zlen; rewrite length_map; lia). rewrite E.
  cbn [set_size set_in g_self]. apply perm_swap.
Qed.

(** A direct write: from malloc's return with [in], the head stores and the return. *)
Lemma giA_direct : forall (pb : list byte) (Σ1 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi : ptr) (bsi : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> Z.of_nat (length bsi) = g_want g * 2 ->
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 inp outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi ->
  ivs_disjoint (fp_of addr (giO1 pi)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO1 pi)) ->
  frm0 fc ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (giO1 pi) ->
  g_direct g <> 0 ->
  implMA (mret (giA_gd pi bsi, 0)) s giA_Q cf.
Proof using Hrng Hdisj Hfields HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hheap Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ1 PMb mob pi bsi s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf Hfd Hms Hli HA FR Henv HART Hfr GH ZS ZQ
         PM Bi Hd Hr Hfc FRS1 SP1 VS1 CR1 LV1 LK1 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpi_r.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. unfold giO1, fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpi_lo.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & Hdr & _). unfold in_int in Hdr.
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  (* in = it; size = want; return 0 *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w2d RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP1; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul ]. }
  intros c1 HA1. exists Σ1.
  destruct (asta_unpin RT Σ1 PMb mob _ c1 HA1) as [HA1' _].
  pose proof (giA_perm_d pi bsi Hli Hdir) as P1.
  split; [| split; [exact FRS1| split; [lia| split; [exact SP1| split; [exact VS1| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK1). }
  apply (asta_mono RT Σ1 (fun _ => True) _ _ c1 (asta_true RT Σ1 PMb _ c1 HA1')).
  intros ms (m' & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK' & GH' & ZS' & MU' & WM'
             & MI').
  destruct (stk_split asegs m' lo (usp + -112) usp STK' ltac:(lia)) as [_ STKf].
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO1 pi)) m m').
  { eapply munch_weaken; [|exact MU']. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O1 pi _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m' (giO1 pi) _ tp lo Henv0 MUo WM' MI') as [Henv1a Hfr1].
  pose proof (Lpop c s m' (giO1 pi) sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv1a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  pose proof (Lmono c s s m m' sp (wz (usp + -112)) [] [] Hfr1 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr1.
  assert (ART' : ART RT Σ1 m').
  { apply (ART_of_munch RT AF Σ1 m m' _ lo HART ltac:(rewrite SP1; exact LOW) MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ' : rw_cells asegs m' (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM' : giA_pm m').
  { apply (giA_pm_munch m m' _ PM MU' WM'). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi' : u8arr asegs m' (addr pi) bsi).
  { apply (gk_u8_munch _ m m' _ bsi Bi MU' WM'). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    rewrite Hli. split; [lia| exact I]. }
  (* the handle's relation *)
  assert (Hsep : Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g)).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. exact Hd1. }
  assert (Hf0 : gz_fields addr g inp outp nxt start skip 0 no how eof past rst ao).
  { unfold gz_fields in Hfields |- *.
    destruct Hfields as (f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9).
    refine (conj f1 (conj f2 (conj f3 (conj f4 (conj f5 (conj f6 (conj _ (conj f8 _)))))))).
    - intros Hq; exfalso; apply Hq; exact Hain.
    - intros Hw. split; [intros Hq; exfalso; exact (Hq Hs0)| exact (proj2 (f9 Hw))]. }
  destruct (init_direct_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' g pi bsi nxt inp outp start skip 0 no
              ti to how eof past rst ao pad0 pad1 p1 p2 Hf0 Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode (Hout0 Hdir) Hdir Hli
              ltac:(lia) ltac:(lia) Hsep GH' ltac:(rewrite Hain; exact ZS')
              ltac:(exists jz; replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia);
                    exact ZQ') Bi' (proj1 PM')
              (proj2 PM') eq_refl) as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr1)|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - unfold giA_gd, fresh_ok, msg_ok, out_ok, comp_live. cbn [set_size set_in g_size g_direct g_out g_strm g_err g_msg].
        split; [split; [intros E; exfalso; cbn in E; lia| intros _; split; [exact (Hout0 Hdir)| exact Hz0]]|].
        split; [exact Hmsgok| intros (_ & _ & E); exfalso; exact (Hdir E)]. }
    unfold giA_gd. cbn [set_size set_in g_size g_fd g_mode g_strm g_x g_seek g_skip g_direct].
    split; [left; split; [reflexivity| pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw8 & _); lia]|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn [set_size set_in g_strm]. rewrite Hz0. exact HPHI0.
  - cbn [ms_mem]. split; [exact ART'| split; [exact MI'| exact STK']].
Qed.

(** The handle with both buffers set (size still 0): what gz_error sees on deflateInit2_'s failure. *)
Definition giA_g2 (pi po : ptr) (bsi bso : list byte) : G :=
  set_out {| b_ptr := Some po; b_data := map bv_unsigned bso |}
          (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g).

Lemma giA_perm_ok : forall (pi po : ptr) (bsi bso : list byte) (d : DS),
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  Permutation (giO2 pi po ++ dblocks d)
              (owned (Some (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d))).
Proof using Hz0 Hs0 HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  intros pi po bsi bso d Hli Hlo. pose proof giA_zparts as (Hw & _).
  assert (E1 : zlen (map bv_unsigned bsi) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  assert (E2 : zlen (map bv_unsigned bso) = g_want g) by (unfold zlen; rewrite length_map; lia).
  unfold giO2, giO1. rewrite (owned_size0 dblocks iblocks g Hs0 Hz0).
  change (owned (Some (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d)))
    with (gz_allocs dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d)).
  unfold gz_allocs. rewrite (gz_owned_ok dblocks iblocks g pi _ po _ d ltac:(lia)). rewrite E1, E2.
  cbn [app init_ok_handle set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_self].
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

(** deflateInit2_ returned Z_OK: the head and stream stores, the return. *)
Lemma giA_okfin : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (d : DS)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (p1' p2' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po ++ dblocks d) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 0 no ao 0 p1' p2') ->
  zrd true m (A + 136) d -> d_tin d = 0 -> d_tout d = 0 -> phi d <= PHI0 ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  ivs_disjoint (fp_of addr (dblocks d)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d)) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (giO2 pi po)))
         (fp_of addr (dblocks d)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po ++ dblocks d) ->
  g_direct g = 0 ->
  implMA (mret (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d, 0)) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hheap Hres CRD fk_of AF Hzrd_weak Hzrd Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ3 PMb mob pi po bsi bso d s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 p1' p2' cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr GH ZS Hzd Hti Hto Hph PM Bi Bo Hd Hr Hdd Hdr Hdf Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO2, giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r Hr'']; subst. inversion Hr'' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpo_r, Hpi_r.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    apply in_or_app. left. unfold giO2, giO1. right. right. left. reflexivity. }
  assert (HinAO : In (A, A + GZ_STATE_SIZE) (fp_of addr (giO2 pi po ++ dblocks d))).
  { unfold fp_of. rewrite map_app. apply in_or_app. left. exact (giA_in_O2 pi po _ giA_self_owned). }
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w5s RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul ]. }
  intros c1 HA1. exists Σ3.
  destruct (asta_unpin RT Σ3 PMb mob _ c1 HA1) as [HA1' _].
  pose proof (giA_perm_ok pi po bsi bso d Hli Hlo) as P1.
  split; [| split; [exact FRS3| split; [lia| split; [exact SP3| split; [exact VS3| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK3). }
  apply (asta_mono RT Σ3 (fun _ => True) _ _ c1 (asta_true RT Σ3 PMb _ c1 HA1')).
  intros ms (m' & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK' & GH' & ZS' & MU' & WM'
             & MI').
  destruct (stk_split asegs m' lo (usp + -112) usp STK' ltac:(lia)) as [_ STKf].
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO2 pi po ++ dblocks d)) m m').
  { eapply munch_weaken; [|exact MU']. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq HinAO) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m' _ _ tp lo Henv0 MUo WM' MI') as [Henv1a Hfr1].
  pose proof (Lpop c s m' _ sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv1a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  pose proof (Lmono c s s m m' sp (wz (usp + -112)) [] [] Hfr1 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr1.
  assert (ART' : ART RT Σ3 m').
  { apply (ART_of_munch RT AF Σ3 m m' _ lo HART ltac:(rewrite SP3; exact LOW) MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (PM' : giA_pm m').
  { apply (giA_pm_munch m m' _ PM MU' WM'). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi' : u8arr asegs m' (addr pi) bsi).
  { apply (gk_u8_munch _ m m' _ bsi Bi MU' WM'). cbn [disjoint_from]. rewrite Forall_forall in Hpisep.
    pose proof (Hpisep _ giA_self_owned) as H. cbv beta in H. cbn [fst snd] in H. unfold GZ_STATE_SIZE in H.
    rewrite Hli. split; [lia| exact I]. }
  assert (Bo' : u8arr asegs m' (addr po) bso).
  { apply (gk_u8_munch _ m m' _ bso Bo MU' WM'). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    rewrite Hlo. split; [lia| exact I]. }
  (* the stream's state across the stores (they miss its private part and its blocks) *)
  assert (Hzd' : zrd true m' (A + 136) d).
  { apply (Hzrd true m m' (A + 136) d Hzd). apply (disj_all_keeps asegs _ _ m m' MU' WM').
    unfold disj_all. apply Forall_cons; [cbn [disjoint_from fst snd]; unfold ZSTREAM_PUB, ZSTREAM_SIZE; split; [lia| exact I]|].
    rewrite Forall_forall. intros [x y] Hxy. rewrite Forall_forall in Hdf. pose proof (Hdf _ Hxy) as Hxy'.
    rewrite Forall_forall in Hxy'. pose proof (Hxy' _ (giA_in_O2 pi po _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in H. split; [lia| exact I]. }
  destruct (init_ok_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_weak m' g pi bsi po bso d nxt inp
              outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode Hdir
              Hli ltac:(lia) ltac:(lia) Hpisep Hlo ltac:(lia) ltac:(lia) Hposep Hdd Hdr Hdf Hti Hto GH'
              ltac:(rewrite Hain; exact ZS') Hzd' Bi' Bo' (proj1 PM') (proj2 PM')) as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr1)|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - unfold init_ok_handle, fresh_ok, msg_ok, out_ok, comp_live.
        cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_direct g_out g_strm g_err
             g_msg g_x x_next s_nout s_aout s_ain s_z b_ptr].
        split; [split; [intros E; exfalso; cbn in E; lia| intros E; exfalso; exact (E Hdir)]|].
        split; [exact Hmsgok| intros _; cbn; lia]. }
    unfold init_ok_handle.
    cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_fd g_mode g_strm g_x g_seek
         g_skip g_direct s_ain x_pos s_src].
    split; [left; split; [reflexivity| pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw8 & _); lia]|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn. exact Hph.
  - cbn [ms_mem]. split; [exact ART'| split; [exact MI'| exact STK']].
Qed.

(** The path block, the only other block gz_error's [Orest] holds here. *)
Local Notation giP := (fst (g_path g), zlen (snd (g_path g)) + 1).

Lemma giA_sbb : forall pi po bsi bso, same_but_bufs (giA_g2 pi po bsi bso) g.
Proof using. intros pi po bsi bso. repeat split. Qed.

(** gz_error returned: return -1. *)
Lemma giA_errfin : forall (pb : list byte) (Σ5 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (g' : G)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (jz' : list byte)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ5 (pin PMb mob) (eq (MS (mkR (wz GZI_GE) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5
                                      a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GZI_GE) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ5 c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) (wz (bv_unsigned sp + -112)) tp lo ->
  ART RT Σ5 m -> frame c sE s mE m sp [] ->
  err_result (giA_g2 pi po bsi bso) Z_MEM_ERROR g' -> msg_ok g' ->
  rw_cells asegs m A (head_cells addr g' nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr asegs m (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p) ((A, A + GZ_STATE_SIZE) :: fp_of addr [giP])) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> rw_cells asegs m (A + 184) [CB 64 jz'] ->
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  frm0 fc ->
  rt_frames RT Σ5 = rt_frames RT Σ -> rt_sp0 RT Σ5 = rt_sp0 RT Σ -> rt_vsh RT Σ5 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ5 ->
  (length (rt_live RT Σ5) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ5) (owned (Some g)) ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) ->
  g_direct g = 0 ->
  implMA (mret (g', -1)) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ5 PMb mob pi po bsi bso g' s m F fc t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4
         t5 t6 jz' cf Hfd Hms HA FR Henv HART Hfr Her Hmok GH Hmsg' ZS ZQ Hp Hfc FRS5 SP5 VS5 CR5 LV5 LK5 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Her as Her0. destruct Her0 as (h' & e' & mg' & Eg' & He' & Hh').
  assert (Hg' : g_size g' = 0 /\ s_z (g_strm g') = ZNone /\ g_path g' = g_path g /\ g_self g' = g_self g).
  { rewrite Eg'. unfold giA_g2. cbn. repeat split; assumption. }
  destruct Hg' as (Hs0' & Hz0' & Epath' & Eself').
  assert (P1 : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) (owned (Some g'))).
  { rewrite (owned_size0 dblocks iblocks g' Hs0' Hz0'). rewrite Epath'. apply perm_skip.
    apply Permutation_sym. apply Permutation_cons_append. }
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ5 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply gi_w8f.
    all: first [exact (addr (g_self g)) | exact FR | exact STK | exact MI | exact LOS | exact USPH | lia | ul]. }
  intros c1 HA1. exists Σ5.
  destruct (asta_unpin RT Σ5 PMb mob _ c1 HA1) as [HA1' _].
  split; [| split; [exact FRS5| split; [lia| split; [exact SP5| split; [exact VS5| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK5). }
  apply (asta_mono RT Σ5 (fun _ => True) _ _ c1 (asta_true RT Σ5 PMb _ c1 HA1')).
  intros ms (u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & STK').
  destruct (stk_split asegs m lo (usp + -112) usp STK' ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s m _ sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv0 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  destruct (init_fail_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m g (giA_g2 pi po bsi bso) g' Z_MEM_ERROR
              nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 (addr pi) (addr po)
              ltac:(rewrite Hain; exact ZS)
              ltac:(exists jz'; replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia);
                    exact ZQ)
              Hp Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode (giA_sbb pi po bsi bso) Her
              ltac:(unfold in_int, Z_MEM_ERROR; lia) GH Hmsg') as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact Hfr|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [rewrite Eself'; reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - split; [| split; [exact Hmok|]].
        + unfold fresh_ok. rewrite Eg'. unfold giA_g2. cbn.
          split; [intros _; split; [exact Hain| exact Hz0]| intros E; exfalso; exact (E Hdir)].
        + unfold out_ok, comp_live. rewrite Eg'. unfold giA_g2. cbn. intros (E & _). exfalso. exact (E Hs0). }
    rewrite Eg'. unfold giA_g2. cbn.
    split; [right; split; reflexivity|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn. rewrite Hz0. exact HPHI0.
  - cbn [ms_mem]. split; [exact HART| split; [exact MI| exact STK']].
Qed.

(** The message block's address (GzAS/GzLeafA's [msg_addr_pos]). *)
Lemma giA_msg_pos : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof using Hrng HfkE Σ Hres CRD lv_of cr_of fk_of RT iblocks dblocks cfk_of.
  intros p bs E. pose proof Hrng as H. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs. cbn [fp_of map]. right.
    exact (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
  specialize (H _ Hin). cbn in H. assert (0 <= zlen bs) by (unfold zlen; lia). lia.
Qed.

(** The path block lies apart from the state block. *)
Lemma giA_path_sep : Forall (fun iv => A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A) (fp_of addr [giP]).
Proof using Hdisj HfkE HenvE Σ mE sE lo c tp sp Hheap Hres CRD lv_of cr_of fk_of RT cl_frames cl_live env iblocks dblocks cfk_of Cl St.
  pose proof giA_owned_out as H. rewrite Forall_forall in H. apply Forall_cons; [| apply Forall_nil].
  pose proof (H _ (in_fp addr _ giP (in_owned_path dblocks iblocks g))) as Hp. cbv beta in Hp. cbn [fst snd] in Hp |- *.
  lia.
Qed.

Lemma giA_perm_err : Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [giP]).
Proof using Hz0 Hs0.
  rewrite (owned_size0 dblocks iblocks g Hs0 Hz0). apply perm_skip. apply Permutation_cons_append.
Qed.

(** free(in) returned: to gz_error(state, Z_MEM_ERROR, "out of memory"), its return, then [giA_errfin]. *)
Lemma giA_err : forall (pb : list byte) (Σ4 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3
                                      a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GZI_F2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (owned (Some g)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ4 = rt_frames RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_vsh RT Σ4 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ4 ->
  (length (rt_live RT Σ4) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ4) (owned (Some g)) (owned (Some g)) ->
  g_direct g = 0 ->
  implMA (gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
            (fun g' => gret gops (g', -1))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hpce cfk_of cstack_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 jz'
         cf Hfd Hms HA FR Henv HART Hfr GH ZS ZQ PM Hfc FRS4 SP4 VS4 CR4 LV4 LK4 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  pose proof Hstk as (_ & _ & _ & _ & Hs5). pose proof Hres as (_ & Hfk2 & HCRD & Hcre & Hcr & Hlv).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Herrg & _ & _ & _ & _ & _
                      & Hpch & Hpl).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  (* to gz_error *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ4 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply gi_w7f. all: first [exact (addr (g_self g)) | exact MI]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ4 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (ERRA (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory) GZI_OOM [giP] nxt (addr pi) (addr po)
                start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_MEM_ERROR; lia) Herrg HA0' HA63 (proj1 Hpl)
                (or_introl eq_refl) ltac:(cbn; lia) giA_path_sep Hmsgok giA_msg_pos) as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite Hpce in EC.
  assert (GHe : rw_cells asegs m A (head_cells addr (giA_g2 pi po bsi bso) nxt (addr pi) (addr po) start skip how eof past
                                     rst pad0 pad1)).
  { change (head_cells addr (giA_g2 pi po bsi bso) nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
      with (hd nxt (g_size g) (addr pi) (addr po)). rewrite Hs0. exact GH. }
  pose proof giA_perm_err as PE.
  eapply implMA_mono.
  { eapply EC. 15: exact HA1.
    - split; [exact (Lperm _ _ _ _ _ _ _ _ PE Henv0)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ PE Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length PE). exact Hbd.
    - cbv beta. split; [exact GHe|]. split; [exact (conj (proj1 (proj1 PM)) Hpch)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (giA_oom_cstr m MI)|]. split; [exact giA_oom_ro|].
      split; [unfold msg_out_of_memory, zlen; cbn; lia|].
      split; [reflexivity|]. split; [unfold GZI_OOM; lia|].
      split; [unfold msg_out_of_memory, zlen, GZI_OOM, SEGTOP_A; cbn; lia|].
      split; intros E; exfalso; exact (E eq_refl).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP4; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ4 VS4). lia.
    - rewrite FRS4. lia.
    - lia.
    - lia. }
  intros g' s' cf' (Σ5 & HC & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta.
  destruct (ASTA_unpack RT Σ5 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Her' & Hmok' & _ & GH2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_GE; lia).
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (HinK : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr [giP]))
    by (left; reflexivity).
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| cbn [cells_size csize]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (Hp2 : u8arr asegs m2 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
  { apply (u8arr_keeps _ m m2 _ (zlen (snd (g_path g)) + 1) _ Hk2); [right; left; reflexivity| |exact (proj1 PM)].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  rewrite gret_mret.
  eapply (giA_errfin pb Σ5 (fun _ => True) (cfg_model cf') pi po bsi bso g' s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ5 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact Her' | exact Hmok' | exact GH2 | exact Hmsg2
    | exact ZS2 | exact ZQ2 | exact Hp2 | exact Hfc2 | rewrite FRS5; exact FRS4 | rewrite SP5; exact SP4
    | rewrite VS5; exact VS4 | lia | lia | | exact Hdir ].
  exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_perm_r _ _ _ _ _ _ PE LK4) LK5).
Qed.

(** free(out) returned: in's check; free(in), its return, then [giA_err]. *)
Lemma giA_free2 : forall (pb : list byte) (Σ4 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x11 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) a0
                                      a1 a2 a3 a4 a5 a6 a7 x2 (wz (A + 48)) x4 x5 x6 (wz SHB) x8 x9
                                      (wz ((A + 48) ≫ 3 + SHB)) x11 t3 t4 t5 t6)
                                   F (wz GZI_F1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ4 = rt_frames RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_vsh RT Σ4 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ4 ->
  (length (rt_live RT Σ4) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ4) (owned (Some g)) (giO1 pi) ->
  g_direct g = 0 ->
  implMA (gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1)))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA FREEA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x11 t3 t4 t5 t6 jz' cf Hfd Hms
         HA FR Henv HART Hfr GH ZS ZQ PM Hfc FRS4 SP4 VS4 CR4 LV4 LK4 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & Hs3 & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ4)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  (* in's check; to free(in) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ4 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w6f RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP4; exact LOW
               | exact INA | exact GH | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ4 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (FREEA [] (owned (Some g)) pi (g_want g * 2)) as FC. unfold call_contract_Au in FC. rewrite Hcpcf in FC.
  eapply implMA_mono.
  { eapply FC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_F2; lia); exact giA_site_f2|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact Henv.
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP4; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ4 VS4). lia.
    - rewrite FRS4. lia.
    - lia.
    - lia. }
  intros r s' cf' (Σ5 & HC & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta.
  destruct (ASTA_unpack RT Σ5 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_F2; lia).
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2) by (apply (giA_pm_keeps m m2 _ PM Hk2); exact giA_gzo_owned).
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  eapply (giA_err pb Σ5 (fun _ => True) (cfg_model cf') pi po bsi bso s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ5 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2 | exact PM2 | exact Hfc2
    | rewrite FRS5; exact FRS4 | rewrite SP5; exact SP4 | rewrite VS5; exact VS4 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK4 LK5) | exact Hdir ].
Qed.

(** deflateInit2_ failed: out's check; free(out), its return, then [giA_free2]. *)
Lemma giA_fail : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (r : Z)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom asegs))) cf ->
  0 < r < 2 ^ 64 ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1))))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA FREEA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ3 PMb mob pi po bsi bso r s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 jz' cf Hfd Hms HA Hr FR Henv HART
         Hfr GH ZS ZQ PM Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & Hs3 & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* out's check; to free(out) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w5f RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW
               | exact INA | exact GH | exact Hr | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & (u1 & u0 & u2 & u3 & u4 & u5 & u6 & u7 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (FREEA [] (giO1 pi) po (g_want g)) as FC. unfold call_contract_Au in FC. rewrite Hcpcf in FC.
  eapply implMA_mono.
  { eapply FC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_F1; lia); exact giA_site_f1|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact Henv.
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP3; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ3 VS3). lia.
    - rewrite FRS3. lia.
    - lia.
    - lia. }
  intros r' s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta.
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_F1; lia).
  pose proof (giA_in_O1 pi _ giA_self_owned) as HinA1.
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 _ PM Hk2). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  eapply (giA_free2 pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ4 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2 | exact PM2 | exact Hfc2
    | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3 | rewrite VS4; exact VS3 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
Qed.

(** From __asan_memset's return: deflateInit2_(strm, level, 8, 31, 8, strategy, "1.3.1", 112), then [giA_okfin] on
    its success, [giA_fail] on its failure. *)
Lemma giA_dinit : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (jm jst : word) (jr : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_MS) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_MS) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [C8 jm; C8 jst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (gbind gops (gd_init2 gops (g_level g) (g_strategy g)) (fun r =>
            match r with
            | inr _ =>
                gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
                  gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
                    (fun g' => gret gops (g', -1))))
            | inl d => gret gops (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d, 0)
            end)) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FREEA Hheap Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ3 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 jm jst jr cf Hfd Hms Hli Hlo HA
         FR Henv HART Hfr GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlev & Hstr & _).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & _ & Hs4 & _). pose proof Hres as (Hfkd & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Hpisep. pose proof (Hpisep _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* to deflateInit2_ *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w4 RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW
               | exact INA | exact GH | exact ZS | exact MI | unfold in_int in *; lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  (* deflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + 136) :: fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: gz_owned dblocks iblocks g)).
  assert (HKx : disj_all [(A + 136, A + 136 + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    unfold fp_of at 1. cbn [map].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    eapply Forall_impl; [|exact Hout]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  assert (HOS : owned_in addr (giO2 pi po) [(A + 136, A + 136 + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (giA_in_O2 pi po _ giA_self_owned)|]. cbn [fst snd]. unfold ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (giO2 pi po) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (giA_in_O2 pi po _ giA_self_owned)|]. cbn [fst snd]. unfold GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      unfold giO2, giO1. unfold fp_of in Hxy |- *. cbn [map In fst snd] in Hxy |- *.
      destruct Hxy as [E|[E|Hxy]]; [left; exact E| right; left; exact E| right; right].
      apply (giA_gzo_owned (x, y)). exact Hxy. }
  (* the stream's home: the state block, an owned entry; and at most five owned entries before the five mallocs *)
  assert (HHOME : exists q n, In (q, n) (giO2 pi po) /\ addr q <= A + 136 /\ A + 136 + ZSTREAM_SIZE <= addr q + n
                              /\ addr q mod 8 = 0 /\ n mod 8 = 0).
  { exists (g_self g), GZ_STATE_SIZE. split; [unfold giO2, giO1; right; right; left; reflexivity|].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE. split; [lia|]. split; [lia|]. split; [exact giA_A8| reflexivity]. }
  pose proof (giA_len_O2 pi po) as HLEN.
  pose proof (DINITA (giO2 pi po) (A + 136) ni 0 ti no ao to (g_level g) (g_strategy g) p1 p2 jm jst jr Kx Hlev Hstr
                ltac:(lia) ltac:(clear - HA16; Z.div_mod_to_equations; lia) HKx HOS HHOME ltac:(lia)) as IC.
  unfold call_contract_A in IC. rewrite Hcpcd in IC.
  assert (ZP1 : rw_cells asegs m (A + 136)
                  (zs_head ni 0 ti no ao to p1 p2 ++ [C8 jm; C8 jst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr])).
  { apply gk_rw_cells_app; [exact ZS|]. rewrite zs_head_size. unfold ZSTREAM_PUB.
    replace (A + 136 + Z.of_nat (Z.to_nat 48)) with (A + 184) by lia. exact ZQ. }
  eapply implMA_mono.
  { eapply IC. 15: exact HA1.
    - exact Henv.
    - cbv beta. split; [exact ZP1|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [reflexivity|]. split; [reflexivity| exact (HKO _)].
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP3; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ3 VS3). lia.
    - rewrite FRS3. lia.
    - lia.
    - lia. }
  intros r s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4).
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_DI; lia).
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
    unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
  assert (Bi2 : u8arr asegs m2 (addr pi) bsi).
  { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g * 2) bsi Hk2); [| lia| exact Bi].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
  assert (Bo2 : u8arr asegs m2 (addr po) bso).
  { apply (u8arr_keeps Kx m m2 (addr po) (g_want g) bso Hk2); [| lia| exact Bo].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  destruct r as [d|rc]; cbv beta iota in Hres2, Henv2, LK4 |- *.
  - destruct Hres2 as (Ee0 & Hti & Hto & (p1' & p2' & ZS2) & Hz2 & Hdi & Hri & Hxi & Hph).
    rewrite gzw_wz in Ee0. unfold Z_OK in Ee0. subst e0.
    rewrite gret_mret.
    eapply (giA_okfin pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso d s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ4 _ _ cf' HC')
      | exact FR2 | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2
      | exact Hz2 | exact Hti | exact Hto | exact Hph | exact PM2 | exact Bi2 | exact Bo2 | exact Hd | exact Hr
      | exact Hdi | exact Hri | exact Hxi | exact Hfc2 | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3
      | rewrite VS4; exact VS3 | lia | lia | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
  - destruct Hres2 as (Ee0 & Hrc & Hirc & ZS2 & (j & ZQ2)).
    unfold gzw in Ee0. subst e0.
    assert (Hr64 : 0 < rc mod 2 ^ 64 < 2 ^ 64).
    { unfold in_int, Z_OK in *. clear - Hrc Hirc. Z.div_mod_to_equations. lia. }
    replace (A + 136 + ZSTREAM_PUB) with (A + 184) in ZQ2 by (unfold ZSTREAM_PUB; lia).
    eapply (giA_fail pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso (rc mod 2 ^ 64) s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ4 _ _ cf' HC') | exact Hr64 | exact FR2
      | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2
      | exact PM2 | exact Hfc2 | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3 | rewrite VS4; exact VS3 | lia | lia
      | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
Qed.

(** gz_init's model from [out]'s allocation on (its [g2] read through: level, strategy and want are [g]'s). *)
Definition giA_mout (pi : ptr) (bsi : list byte) (po : ptr) : @M St (G * Z)%type :=
  gbind gops (gfresh gops po (g_want g)) (fun outb =>
    gbind gops (gd_init2 gops (g_level g) (g_strategy g)) (fun r =>
      match r with
      | inr _ =>
          gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (set_out {| b_ptr := Some po; b_data := outb |}
                                         (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g))
                          Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1))))
      | inl d => gret gops (init_ok_handle g pi (map bv_unsigned bsi) po outb d, 0)
      end)).

(** malloc(want) returned [out]: the model learns its bytes; out = it; __asan_memset(strm + 64, 0, 24) clears
    zalloc / zfree / opaque, then [giA_dinit]. *)
Lemma giA_out : forall (pb : list byte) (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 x9 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GZI_M2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 x2 (wz (A + 48)) (wz (A + 64)) (wz (A + 136)) x6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) x9 (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
                                      t3 t4 t5 t6)
                                   F (wz GZI_M2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ2 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (giA_mout pi bsi po) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 x9 cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB.
  unfold giO2, giO1 in HHB. unfold fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpo_lo HHB']; subst. cbn [fst snd] in Hpo_lo.
  pose proof Hr as Hr'. unfold giO2, giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r _]; subst. cbn [fst snd] in Hpo_r.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Hpisep. pose proof (Hpisep _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ2)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* the model learns out's bytes *)
  unfold giA_mout. rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  apply (FRESHA po (g_want g) s _ cf (map bv_unsigned bso));
    [unfold zlen; rewrite length_map; exact Hlo| apply gk_bytes_range|]. cbv beta.
  (* out = it; to __asan_memset(strm + 64, 0, 24) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w3 RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP2; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | lia | ul
            | exact (addr (g_self g)) | exact (wz 0) ]. }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ2 _ _ c5 HA5x) as (ms5 & (m5 & u0 & u1 & u2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 &
                                                    -> & FR5 & STK5 & GH5 & ZS5 & MU5 & WM5 & MI5) & HA5).
  clear HA5x.
  (* what the head writes keep *)
  assert (MU5' : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO2 pi po)) m m5).
  { eapply munch_weaken; [|exact MU5]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O2 pi po _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m5 _ _ tp lo Henv0 MU5' WM5 MI5) as [Henv5a Hfr5].
  assert (Henv5 : envA Σ2 c s m5 (giO2 pi po) (wz (usp + -112)) tp lo)
    by exact (conj Henv5a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m m5 _ lo HART ltac:(rewrite SP2; exact LOW) MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ5 : rw_cells asegs m5 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM5 : giA_pm m5).
  { apply (giA_pm_munch m m5 _ PM MU5 WM5). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi5 : u8arr asegs m5 (addr pi) bsi).
  { apply (gk_u8_munch _ m m5 _ bsi Bi MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  assert (Bo5 : u8arr asegs m5 (addr po) bso).
  { apply (gk_u8_munch _ m m5 _ bso Bo MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m5 sp (wz (usp + -112)) [] [] Hfr5 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr5.
  (* __asan_memset(strm + 64, 0, 24): zalloc, zfree, opaque *)
  destruct (asta_unpin RT Σ2 PMb mob _ c5 HA5) as [_ Ho5].
  destruct (gk_split64 m5 (A + 184) jz ZQ5) as (zm & zst & za & zf & zo & zr & ZQ5').
  change [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] with ([C8 zm; C8 zst] ++ [C8 za; C8 zf; C8 zo] ++ [CB 24 zr])
    in ZQ5'.
  apply rw_cells_app in ZQ5' as (ZQa & ZQbc). apply rw_cells_app in ZQbc as (ZQb & ZQc).
  cbn [cells_size csize Nat.add] in ZQb, ZQc.
  replace (A + 184 + Z.of_nat 16) with (A + 200) in ZQb by lia.
  replace (A + 184 + Z.of_nat 16 + Z.of_nat 24) with (A + 224) in ZQc by lia.
  pose proof (proj2 ZQb) as WZb. cbn [cells_size csize Nat.add] in WZb. change (Z.of_nat 24) with 24 in WZb.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMb mob c5 HA5); [| exact Ho5].
  eapply cps_conseq.
  { exact (MSETA Σ2 (pin PMb mob) (wz GZI_MS) (wz (usp + -112)) gp tp u0 u1 u2 (wz A) (wz (A + 44)) (wz (A + 200))
             (wz 0) (wz 24) d3 d4 d5 d6 d7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64)) (wz (A + 136)) (wz (A + 96)) (wz SHB)
             (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
             u3 u4 u5 u6 F fc m5 (A + 200) 24 (Z_to_bv 8 0) lo
             (pin_fdfs_only PMb mob Hfd) (pin_mat_stable PMb mob Hms) eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia)
             ltac:(split; [intros _; split; [exact (acc_sub asegs m5 A 248 (A + 200) 24
                                                          (proj2 (af_acc_live RT AF Σ2 m5 A 248 ART5 INA)) ltac:(lia)
                                                          ltac:(lia))
                                             | left; exists A, 248; split; [exact INA| lia]]|];
                   split; [intros k Hk; right; right; left; exists A, 248; split; [exact INA| lia]| exact WZb])
             ART5 MI5
             ltac:(unfold call_ok; rewrite ESP1; split; [exact STK5|]; split; [rewrite SP2; exact LOW|];
                   split; [lia|]; split; [lia|]; clear - USP16; Z.div_mod_to_equations; lia)). }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ2. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ2 _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & (ART6 & MI6 & WM6 & STK6) & PRES & BZ)
                                              & HA6).
  rewrite ret_pc_even in HA6 by (unfold GZI_MS; lia).
  rewrite ESP1 in STK6.
  (* the env back by law_A_keep: the memset writes inside the state block *)
  assert (AGR : forall a : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -112))) (bv_unsigned a) ->
                  aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -112))) (bv_unsigned a) ->
                  outside (fp_of addr (giO2 pi po)) (bv_unsigned a) -> m6 a = m5 a).
  { intros a Hc _ Ho. apply PRES; [exact Hc|]. intros Hin.
    pose proof (outside_in _ _ _ _ Ho (giA_in_O2 pi po _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (HlawA Σ2 Σ2 c s m5 (giO2 pi po) (wz (usp + -112)) tp lo s m5 m6 (giO2 pi po) (wz (usp + -112)) Henv5
              ART5 (Z.le_refl _) Henv5 ART5 AGR WM6 MI6 ltac:(rewrite ESP1; exact STK6)) as [Henv6a Hfr6].
  pose proof (Lmono c s s m5 m6 sp (wz (usp + -112)) [] [] Hfr6 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr6.
  rewrite ESP1 in PRES.
  assert (CL : forall x, A <= x < A + 200 -> aclient (rt_live RT Σ2) (rt_frames RT Σ2) (usp + -112) x
                                              /\ ~ (A + 200 <= x < A + 200 + 24)).
  { intros x Hx. split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (GH6 : rw_cells asegs m6 A (hd nxt 0 (addr pi) (addr po))).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 A _ PRES); [| exact GH5]. intros x Hx. rewrite gz_head_size in Hx. apply CL. lia. }
  assert (ZS6 : rw_cells asegs m6 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZS5]. intros x Hx. rewrite zs_head_size in Hx.
    unfold ZSTREAM_PUB in Hx. apply CL. lia. }
  assert (ZQa6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQa]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply CL. lia. }
  assert (ZQc6 : rw_cells asegs m6 (A + 224) [CB 24 zr]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQc]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (ZQb6 : rw_cells asegs m6 (A + 200) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
  { apply gk_rw_zero3; [exact BZ| exact (wr_at_transport asegs m5 m6 _ _ WZb WM6)]. }
  assert (ZQ6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]).
  { change [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]
      with ([C8 zm; C8 zst] ++ [C8 (wz 0); C8 (wz 0); C8 (wz 0)] ++ [CB 24 zr]).
    apply rw_cells_app. split; [exact ZQa6|]. cbn [cells_size csize Nat.add].
    replace (A + 184 + Z.of_nat 16) with (A + 200) by lia. apply rw_cells_app. split; [exact ZQb6|].
    cbn [cells_size csize Nat.add]. replace (A + 200 + Z.of_nat 24) with (A + 224) by lia. exact ZQc6. }
  assert (FR6 : rw_cells asegs m6 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact FR5]. intros x Hx. unfold gi_frame in Hx.
    cbn [cells_size csize Nat.add] in Hx. split; [left; ul| lia]. }
  (* the blocks and the path / message are live chunks outside the state block *)
  assert (LIVEO : forall p n, In (p, n) (giO2 pi po) -> In (addr p, n) (rt_live RT Σ2)).
  { intros p n Hin. rewrite Forall_forall in Hlive. exact (Hlive (p, n) Hin). }
  assert (PM6 : giA_pm m6).
  { apply (giA_pm_pres _ _ _ _ _ m5 m6 PM5 PRES). intros [x y] Hiv z Hz. cbn [fst snd] in Hz.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p n] & Epn & Hpn). cbn [fst snd] in Epn. injection Epn as <- <-.
    pose proof (LIVEO p n ltac:(unfold giO2, giO1; right; right; right; exact Hpn)) as Hl.
    rewrite Forall_forall in Hout. pose proof (Hout _ (in_fp addr _ (p, n) Hpn)) as Ho. cbn [fst snd] in Ho.
    split; [right; right; left; exists (addr p), n; split; [exact Hl| lia]| unfold GZ_STATE_SIZE in Ho; lia]. }
  assert (Bi6 : u8arr asegs m6 (addr pi) bsi).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bsi PRES); [| exact Bi5]. intros x Hx. rewrite Hli in Hx.
    pose proof (LIVEO pi (g_want g * 2) ltac:(right; left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpi.
    split; [right; right; left; exists (addr pi), (g_want g * 2); split; [exact Hl| lia]| lia]. }
  assert (Bo6 : u8arr asegs m6 (addr po) bso).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bso PRES); [| exact Bo5]. intros x Hx. rewrite Hlo in Hx.
    pose proof (LIVEO po (g_want g) ltac:(left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpo.
    split; [right; right; left; exists (addr po), (g_want g); split; [exact Hl| lia]| lia]. }
  eapply (giA_dinit pb Σ2 PMb mob pi po bsi bso s m6 F6 fc);
    [ exact Hfd | exact Hms | exact Hli | exact Hlo | exact HA6 | exact FR6
    | exact (conj Henv6a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))) | exact ART6
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr5) Fr6) | exact GH6 | exact ZS6
    | exact ZQ6 | exact PM6 | exact Bi6 | exact Bo6 | exact Hd | exact Hr | exact Hfc | exact FRS2 | exact SP2
    | exact VS2 | exact CR2 | exact LV2 | exact LK2 | exact Hdir ].
Qed.

(** malloc(want * 2) returned [in], a compressing write: in = it, the direct test, malloc(want), then [giA_out]. *)
Lemma giA_comp : forall (pb : list byte) (Σ1 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi : ptr) (bsi : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> Z.of_nat (length bsi) = g_want g * 2 ->
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 inp outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi ->
  ivs_disjoint (fp_of addr (giO1 pi)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO1 pi)) ->
  frm0 fc ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  rt_credit RT Σ - 134217728 <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ) + 1)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (giO1 pi) ->
  g_direct g = 0 ->
  implMA (gbind gops (gmalloc gops (g_want g)) (fun pout =>
            match pout with
            | None => gbind gops (gfree gops (Some pi)) (fun _ =>
                        gbind gops (gz_error gops (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g)
                                      Z_MEM_ERROR (Some msg_out_of_memory)) (fun g' => gret gops (g', -1)))
            | Some po => giA_mout pi bsi po
            end)) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ1 PMb mob pi bsi s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf Hfd Hms Hli HA FR Henv HART Hfr GH ZS ZQ
         PM Bi Hd Hr Hfc FRS1 SP1 VS1 CR1 LV1 LK1 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & Hs2 & _ & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpi_r.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. unfold giO1, fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpi_lo.
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  assert (Mw : mcost (g_want g) = 134217728) by (apply giA_mc_small; lia).
  (* in = it; the direct test; to malloc(want) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w2c RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP1; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul
            | exact (addr (g_self g)) ]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3x) as (ms3 & (m3 & w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 &
                                                    w5 & w6 & -> & FR3 & STK3 & GH3 & ZP3 & MU3 & WM3 & MI3) & HA3).
  clear HA3x.
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO1 pi)) m m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O1 pi _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m3 (giO1 pi) _ tp lo Henv0 MU3' WM3 MI3) as [Henv3a Hfr3].
  assert (ART3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m m3 _ lo HART ltac:(rewrite SP1; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ3 : rw_cells asegs m3 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM3 : giA_pm m3).
  { apply (giA_pm_munch m m3 _ PM MU3 WM3). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi3 : u8arr asegs m3 (addr pi) bsi).
  { apply (gk_u8_munch _ m m3 _ bsi Bi MU3 WM3). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m3 sp (wz (usp + -112)) [] [] Hfr3 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr3.
  (* malloc(want) *)
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (MALLOCA (giO1 pi) (g_want g) ltac:(lia)
                       ltac:(unfold giO1; cbn [length]; pose proof giA_owned_len; lia)) as MC.
  unfold call_contract_Au in MC. rewrite Hcpcm in MC.
  eapply implMA_mono.
  { eapply MC. 16: exact HA3.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_M2; lia); exact giA_site_m2|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact (conj Henv3a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact ART3.
    - unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [rewrite SP1; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). lia.
    - rewrite FRS1. lia.
    - rewrite Mw. lia.
    - lia. }
  intros rout s' cf4 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta.
  destruct (ASTA_unpack RT Σ2 _ _ cf4 HC) as (ms4 & (Hpost & Haft) & HC4). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & x3 & x4 & x5 & x6 & F4 & fc4 & m4 &
                     -> & Hfc4 & Henv4 & Hfr4 & Hk4 & Hres2).
  destruct Hres2 as (po & -> & Ef0 & Hpo0 & Hpo1 & Hwo & (bso & Hlo & Hbo) & Dpo). subst f0.
  cbv beta iota in Henv4, LK2 |- *.
  cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
  rewrite ret_pc_even in HC4 by (unfold GZI_M2; lia).
  rewrite Mw in CR2.
  assert (FR4 : rw_cells asegs m4 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ FR3). intros yq Hyq.
    apply (Labove c s s' m3 m4 (wz (usp + -112)) [] yq Hfr4); [rewrite ESP1; lia| exact I]. }
  pose proof (giA_in_O1 pi _ giA_self_owned) as HinA1.
  assert (GH4 : rw_cells asegs m4 A (hd nxt 0 (addr pi) outp)).
  { apply (rw_cells_keeps _ m3 m4 A _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH3]. }
  assert (ZP4 : rw_cells asegs m4 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP3]. }
  assert (ZQ4 : rw_cells asegs m4 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ3]. }
  assert (PM4 : giA_pm m4).
  { apply (giA_pm_keeps m3 m4 _ PM3 Hk4). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  assert (Bi4 : u8arr asegs m4 (addr pi) bsi).
  { apply (u8arr_keeps _ m3 m4 (addr pi) (g_want g * 2) bsi Hk4); [| lia| exact Bi3].
    unfold giO1, fp_of. cbn [map In fst snd]. left. reflexivity. }
  assert (Bo4 : u8arr asegs m4 (addr po) bso) by (split; [exact Hbo| rewrite Hlo; exact Hwo]).
  pose proof (Lmono c s s' m3 m4 sp (wz (usp + -112)) [] [] Hfr4 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr4.
  eapply (giA_out pb Σ2 (fun _ => True) (cfg_model cf4) pi po bsi bso s' m4 F4 fc4);
    [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ2 _ _ cf4 HC4)
    | exact FR4 | exact Henv4 | exact ART4
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr3) Fr4)
    | exact GH4 | exact ZP4 | exact ZQ4 | exact PM4 | exact Bi4 | exact Bo4
    | exact (conj Dpo Hd)
    | apply Forall_cons; [exact (conj Hpo0 Hpo1)| exact Hr]
    | exact Hfc4 | rewrite FRS2; exact FRS1 | rewrite SP2; exact SP1 | rewrite VS2; exact VS1 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2) | exact Hdir ].
Qed.

Lemma giA_direct_in : forall b, g_direct (set_in b g) = g_direct g.
Proof using. reflexivity. Qed.
Lemma giA_want_in : forall b, g_want (set_in b g) = g_want g.
Proof using. reflexivity. Qed.

(** The entry: the frame, malloc(want * 2), the model learning [in]'s bytes, then the direct test: [giA_direct] or
    [giA_comp]. *)
Lemma giA_entry : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GZI mE)) cf ->
  implMA (gz_init gops g) sE giA_Q cf.
Proof using Hrng Hdisj Hzz Hmsg Hpath Hfields Hzs Hhead jz p2 p1 pad1 pad0 ao rst past eof how to ti no ni skip start outp inp nxt HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HcallE as (ST0 & _ & _ & _ & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  pose proof Hstk as (_ & Hs2 & _ & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  assert (Mw2 : mcost (g_want g * 2) = 134217728) by (apply giA_mc_small; lia).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  (* the entry: the frame, then malloc(want * 2) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (gi_w1 RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0 | exact USPH
            | exact LOS | exact HAlo' | exact (af_client_consts RT AF Σ mE HartE) | exact Hhead | exact Hzs | exact MI
            | lia | ul | exact (addr (g_self g)) ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (pb & m1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 &
                                                   u5 & u6 & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Henv1a : env c sE m1 (owned (Some g)) (wz (usp + -112)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -112)) tp lo HenvE0); [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 112) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (ZQ1 : rw_cells asegs m1 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact Hzz| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM1 : giA_pm m1).
  { apply (giA_pm_munch mE m1 _ (conj Hpath Hmsg) MU1 WM1). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  (* malloc(want * 2) *)
  unfold gz_init. rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (MALLOCA (owned (Some g)) (g_want g * 2) ltac:(lia) ltac:(pose proof giA_owned_len; lia)) as MC.
  unfold call_contract_Au in MC. rewrite Hcpcm in MC.
  eapply implMA_mono.
  { eapply MC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_M1; lia); exact giA_site_m1|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact (conj Henv1a (conj HtpE (conj HliveE (conj HclE (conj HcfE HbdE))))).
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [lia|]. split; [lia|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - rewrite Mw2. lia.
    - lia. }
  intros rin s1' cf2 (Σ1 & HC & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres1).
  destruct Hres1 as (pi & -> & Ee0 & Hpi0 & Hpi1 & Hwi & (bsi & Hli & Hbi) & Dpi). subst e0.
  cbv beta iota in Henv2, LK1 |- *.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_M1; lia).
  rewrite Mw2 in CR1.
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE s1' m1 m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 inp outp)).
  { apply (rw_cells_keeps _ m1 m2 A _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH1]. }
  assert (ZP2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m1 m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP1]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m1 m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ1]. }
  assert (PM2 : giA_pm m2) by (apply (giA_pm_keeps m1 m2 _ PM1 Hk2); exact giA_gzo_owned).
  assert (Bi2 : u8arr asegs m2 (addr pi) bsi) by (split; [exact Hbi| rewrite Hli; exact Hwi]).
  pose proof (Lmono c sE s1' m1 m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  (* the model learns in's bytes; the direct test *)
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  apply (FRESHA pi (g_want g * 2) s1' _ cf2 (map bv_unsigned bsi));
    [unfold zlen; rewrite length_map; exact Hli| apply gk_bytes_range|]. cbv beta zeta.
  rewrite giA_direct_in.
  destruct (Z.eqb_spec (g_direct g) 0) as [Hd0|Hd0]; cbv iota.
  - rewrite giA_want_in.
    eapply (giA_comp pb Σ1 (fun _ => True) (cfg_model cf2) pi bsi s1' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact (asta_pin RT Σ1 _ _ cf2 HC') | exact FR2
      | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) | exact GH2 | exact ZP2 | exact ZQ2
      | exact PM2 | exact Bi2 | exact (conj Dpi Hdisj) | apply Forall_cons; [exact (conj Hpi0 Hpi1)| exact Hrng]
      | exact Hfc2 | exact FRS1 | exact SP1 | exact VS1 | lia | lia | exact LK1 | exact Hd0 ].
  - rewrite gret_mret.
    eapply (giA_direct pb Σ1 (fun _ => True) (cfg_model cf2) pi bsi s1' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact (asta_pin RT Σ1 _ _ cf2 HC') | exact FR2
      | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) | exact GH2 | exact ZP2 | exact ZQ2
      | exact PM2 | exact Bi2 | exact (conj Dpi Hdisj) | apply Forall_cons; [exact (conj Hpi0 Hpi1)| exact Hrng]
      | exact Hfc2 | exact FRS1 | exact SP1 | exact VS1 | lia | lia | exact LK1 | exact Hd0 ].
Qed.

End Z.

(** The handle's cells at the entry, then [giA_entry]. *)
Lemma giA_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GZI mE)) cf ->
  implMA (gz_init gops g) sE giA_Q cf.
Proof using HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof HgfE as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Hain in Hzs. unfold GZ_OFF_STRM in Hzs. rewrite Hs0 in Hhead.
  unfold gz_zstate in Hz. rewrite Hz0 in Hz. destruct Hz as [jz Hz].
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in Hz by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
  eapply (giA_entry nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 jz); eassumption.
Qed.

End Paths.

Theorem gz_init_okA :
  gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    RT nstep fk_of cr_of lv_of phi PHI0.
Proof using ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap Halign HlawA Hres HPHI0 CRD Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce Hpc cfk_of cstack_of cpc_of gbind_mbind gret_mret.
  unfold gz_init_stmtA, gz_contract_A, call_contract_A. intros g file Hs0 Hmode Hain Hz0 Hout0 Hmsgok.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as [Hf Ha0].
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA16 _]. cbn [fst] in HA16.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply (giA_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ); eassumption.
Qed.

End Main.
