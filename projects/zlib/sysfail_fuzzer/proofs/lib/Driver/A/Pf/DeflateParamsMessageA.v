(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsOutputA DeflateParamsBoundA
  DeflateParamsStreamA DeflateParamsCursorA StreamMessageCallA StreamMessageDataA DictionaryOutput7A DeflateNewMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module Output:=DeflateParamsOutputA.
Module S:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites.note_msg_siteSA.
Section Message.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation OPB04 := DeflateParamsBoundA.bounded.
#[local] Abbreviation held04 := Q.held04.
#[local] Abbreviation room04 := Q.room04.
#[local] Abbreviation nt_post04 := (Q.nt_post04 AI OPB04).
Theorem message : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q rcw : word) (k hn : Z) (z : zstrm)
      (ds : deflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 p q -> room04 d0 k d -> 0 <= k <= 61 ->
    held04 d slot z ds hn -> frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg psa_so set_so_psa z d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc outl w40 w56 p q rcw s7 s8 s9 s10 s11
                              SA4_RET_MSG k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_MSG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz pv) a2 a3 a4 a5 a6 a7
             (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_note_msg) fc None m (seg_rom psegsAS)).
Proof.
 intros F FB R d0 d s m sv hw slot pv so oc outl w40 w56 p q rcw k hn z ds t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (c & z0 & ds0 & n0 & old & held0 & ptr & out & global & cap & size & curs & buf & saved & typed) room kr held f0.
 pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & _). pose proof held as (small & at_slot).
 destruct (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 destruct (DictionaryOutput7A.stack F ok top) as (depth & floor & align & stack).
 destruct (Output.room d0 k d room kr) as (pc & output).
 destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds hn pv inv small at_slot ptr)
   as (la & lb & er & hs & hp & a & sz & opened & lib & rep & inla & base & span & (blk & pos & hi & a16) & dr & sr & zero).
 destruct rep as (ds' & eqd & (st & pp & gh & zs & _) & _).
 destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & msg & field) & _).
 pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
 assert (gs:glob_shzSA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
 destruct (StreamMessageDataA.deflate m _ ma mi (proj1 gs) msg) as (null & contents).
 pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ blk) as (img & lo & upper & under).
 pose proof (@ATOP_hi rc). pose proof ok as (_ & stack_floor & _).
 assert (shadow:u8ro psegsAS m (shadow_of (pv+48)) [Z_to_bv 8 0]).
 { replace (pv+48) with (a+64) by lia. apply (DeflateParamsCursorA.field_shadow m a sz 64 zero a16);lia. }
 assert (rngdata:rng R (pv+48) 8) by (eapply ExecF.rng_sub;[exact dr|lia|lia]).
 assert (rngsh:rng R (shadow_of (pv+48)) 1).
 { eapply ExecF.rng_sub;[exact sr| |];unfold shadow_of,AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,SHB;
   rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
 unfold arm_regsSA;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
 { eapply (StreamMessageCallA.call (arm_ctxA F FB) R d s m c z pv (ma mod 2^64) (ac_s1 F));
   [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|exact floor|exact align|
    rewrite Z_to_bv_mod64;exact field|change ((pv+48) mod 8=0);Z.div_mod_to_equations;lia|lia|
    left;change (pv+48+8<=ac_lo F);lia|change (pv+48+8<=2^47);lia|exact shadow|exact rngdata|exact rngsh|exact null|exact contents|exact output|exact f0]. }
 intros r sx Rx ms (grow & call).
 eapply (Output.after resv F FB R d0 d s m c sv hw slot pv so oc outl w40 w56 p q rcw s7 s8 s9 s10 s11 SA4_RET_MSG k (S.nm_lineSA z) r sx Rx ms z ds hn);
   try eassumption;[split;[unfold zlength;lia|apply DeflateNewMessageA.length_bound]|apply bv_eq;vm_compute;reflexivity].
Qed.
End Message.
