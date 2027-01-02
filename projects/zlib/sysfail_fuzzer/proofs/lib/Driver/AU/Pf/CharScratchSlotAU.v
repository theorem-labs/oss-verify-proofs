(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Walk InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzCallInstFkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU CharNativeStartAU WriterBufferInputAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation base := CharNativeStartAU.local_base.
#[local] Abbreviation localsp := CharNativeStartAU.local_sp.
#[local] Abbreviation live f bs := (if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).
Section Slot.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AI).
  Definition location L t f :=
    (f=0 /\ base t f=t-64) \/
    (f<>0 /\ base t f=f /\ ABase.al_fake L+36864<=f /\ f+64<=ABase.al_fake L+AFake_iface.FAKESZ /\ ABase.ablk f (f+64)).

  Lemma locate L R st blocks m t f : heap L R st (live f blocks) m -> location L t f.
  Proof.
    intros H. unfold location,base. destruct (Z.eqb_spec f 0) as [E|NE];[auto|right].
    pose proof H as (_ & _ & _ & FA).
    destruct (AFake_iface.afake_lb L _ m 0 f 64 FA (or_introl eq_refl)) as (_ & _ & _ & _ & BEG & END & B & _).
    auto.
  Qed.

  Lemma bounds L t f lo sp :
    ATOP+4096<=lo -> lo+4096<=t -> t<=sp-96 -> sp<2^47 -> location L t f ->
    let b:=base t f in 0<=b /\ b+64<=sp-72 /\ amem_rng b 64 /\
    ((lo<=b /\ b+64<=sp) \/ (ABase.al_fake L<=b /\ b+64<=ABase.al_fake L+AFake_iface.FAKESZ)).
  Proof.
    intros LOW ROOM HIGH U [[_ ->]|(_ & -> & BEG & END & B)]; cbv zeta.
    - pose proof (@ATOP_lo rc). unfold amem_rng,HIGHMEM_LO;intuition lia.
    - pose proof (ABase.ablk_lin _ _ B) as (_ & P & TOP & _). split;[lia|]. split;[lia|]. split;[|right;lia].
      destruct B as [[A X]|[A X]];[left|right];unfold ABase.KLS,SHB,HIGHMEM_LO in *;intuition lia.
  Qed.

  Lemma holds L R st blocks m lo sp t f :
    heap L R st (live f blocks) m -> ATOP+4096<=lo -> lo+4096<=t -> t<=sp-96 -> sp<2^47 ->
    stk psegsAUS m (localsp t f) sp ->
    exists old,rw_cells psegsAUS m (base t f+32) [C1 old].
  Proof.
    intros HP LOW ROOM TOP HIGH ST. pose proof (locate L R st blocks m t f HP) as LOC.
    pose proof (bounds L t f lo sp LOW ROOM TOP HIGH LOC) as (BP & BS & AM & _).
    set (b:=base t f) in *. assert (CELL:exists junk,rw_cells psegsAUS m (b+32) [CB 1 junk]).
    { destruct LOC as [[EQ B]|(NE & B & BEG & END & BK)].
      - subst f. unfold localsp,base in ST. rewrite Z.eqb_refl in ST.
        pose proof (proj1 (stk_split psegsAUS m (t-64) (b+33) sp ST ltac:(lia))) as S1.
        destruct (stk_carve psegsAUS m (t-64) (b+33) 1 S1 ltac:(lia)) as [_ [junk JU]].
        exists junk;replace (b+32) with (b+33-Z.of_nat 1) by lia;exact JU.
      -  rewrite (proj2 (Z.eqb_neq f 0) NE) in HP.
        pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & (all & DC) & _).
        destruct (WriterBufferInputAU.slice_cells psegsAUS m (ABase.al_fake L+4096) _ (b+32-(ABase.al_fake L+4096)) 1 DC) as [junk J];try lia.
        + cbn [cells_size csize]. unfold AFake_iface.FAKESZ in *;cbn;lia.
        + exists junk;replace (b+32) with (ABase.al_fake L+4096+(b+32-(ABase.al_fake L+4096))) by lia;exact J. }
    destruct CELL as (junk & J). assert (N:length junk=1%nat) by exact (proj1 (proj1 (proj1 J))).
    destruct junk as [|old [|other tail]];try discriminate. exists old. eapply rw_cells_recast;[exact J|cbn;tauto|reflexivity|reflexivity].
  Qed.

  Lemma private L R st blocks m lo sp t f :
    heap L R st (live f blocks) m -> ATOP+4096<=lo -> lo+4096<=t -> t<=sp-96 -> sp<2^47 ->
    ~GzCallInstSAU.gzc_aclientA AI blocks sp (base t f+32).
  Proof.
    intros HP LOW ROOM TOP HIGH. pose proof (locate L R st blocks m t f HP) as LOC.
    pose proof (bounds L t f lo sp LOW ROOM TOP HIGH LOC) as (B0 & BSP & AM & PLACE).
    set (b:=base t f) in *. intros [stack|[(iv & inside & range)|[(ob & member & range)|(y & who & EQ)]]];[lia| | |].
    - pose proof (AMalloc_iface.AI_aci_img AI iv inside). destruct LOC as [[_ pos]|(_ & pos & _ & _ & B)];fold b in pos.
      + pose proof (@ATOP_lo rc). assert (ABase.AIMG_HI<0x200000000000) by (vm_compute;reflexivity);lia.
      + pose proof (ABase.ablk_lin _ _ B);lia.
    - destruct LOC as [[EQ pos]|(NE & pos & _ & _ & B)];fold b in pos.
      + subst f. rewrite Z.eqb_refl in HP. pose proof (AMalloc_iface.AI_block_bounds AI L R st blocks m ob HP member);lia.
      + rewrite (proj2 (Z.eqb_neq f 0) NE) in HP.
        destruct (GzCallInstFkSAU.gzc_fk_disjA AI L R st blocks m 0 f 64 ob HP member) as [apart _];lia.
    - assert (Y:0<=y<2^47).
      { destruct who as [stack|[(iv & inside & range)|(cls & start & n & member & range)]].
        - pose proof (@ATOP_lo rc);lia.
        - pose proof (AMalloc_iface.AI_aci_img AI iv inside). pose proof (AMalloc_iface.AI_aci_lo AI iv inside).
          assert (ABase.AIMG_HI<2^47) by (vm_compute;reflexivity);lia.
        - assert (I:In (ABase.mkABlock (ABase.ABFake cls) start n) (live f blocks)) by (destruct (f=?0);[exact member|now right]).
          pose proof (AMalloc_iface.AI_block_bounds AI L R st _ m _ HP I) as A.
          change (ABase.AIMG_HI<=start /\ 0<=n /\ start+n<=ATOP) in A. pose proof (@ATOP_hi rc).
          assert (0<ABase.AIMG_HI) by (vm_compute;reflexivity);lia. }
      pose proof (ABase.shad_in_band y Y). unfold amem_rng,HIGHMEM_LO,SHB,ABase.KLS in *;intuition lia.
  Qed.

  Lemma write L R st blocks m mw lo sp t f :
    let b:=base t f in let W:=CharNativeMemoryAU.entered (ABase.al_fake L) lo sp t f in
    heap L R st (live f blocks) m -> ATOP+4096<=lo -> lo+4096<=t -> t<=sp-96 -> sp<2^47 ->
    wmono psegsAUS m mw -> munch [(b+32,b+33)] m mw ->
    heap L R st (live f blocks) mw /\ munch W m mw.
  Proof.
    intros b W HP LOW ROOM TOP HIGH WM MU. pose proof (locate L R st blocks m t f HP) as LOC.
    pose proof (bounds L t f lo sp LOW ROOM TOP HIGH LOC) as (B0 & BSP & AM & PLACE).
    split.
    - eapply AMalloc_iface.AI_frame;[exact HP|exact MU|exact WM|]. constructor;[|constructor]. cbn [fst snd].
      destruct LOC as [[_ B]|(NE & B & _)]. fold b in B.
      + left;left;lia.
      + left;right;right. exists 0,f,64;split;[rewrite (proj2 (Z.eqb_neq _ _) NE);now left|lia].
    - eapply munch_weaken;[|exact MU]. intros a OUT. unfold W,CharNativeMemoryAU.entered in OUT.
      destruct LOC as [[E B]|(NE & B & LO & HI & _)].
      + rewrite E,Z.eqb_refl in OUT. unfold CharNativeMemoryAU.windows,CharNativeMemoryAU.ranges in OUT. cbn [outside fst snd] in *;unfold b;intuition lia.
      + rewrite (proj2 (Z.eqb_neq _ _) NE) in OUT. unfold CharNativeMemoryAU.completed in OUT. cbn [outside fst snd] in *;unfold b;intuition lia.
  Qed.
End Slot.
