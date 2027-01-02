(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the premise `sp <= ac_sp F` is `sp <= ac_sp F - 32`. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(* reloc14 67ae1622c15312adb5d4dadc2ddc7618 *)
(*         (ASan note_msg site, r0 STATEMENT           ; claim ACK                 ): note_msg_siteAo_stmt, an arm's call
   of dsl.c's note_msg(V, s) (dsl.c 542), a real 152-byte function on the ASan image ([a1115]): a 32-byte frame; the
   shadow check of s->msg's cell (s + 48) and its load; msg = NULL -> a tail call of dsl_note(V, "  msg none\n"); else
   strlen(msg) through the interceptor and a tail call of dsl_report(V, "  msg", 0, msg, len). The model is
   ZArmsGen.note_msg. It is stated OPENED, as       's A_nsiteSo: MemInvAo at the caller's LA / LBL / errv comes in, and
   the post is A_nsiteSo.note_postAo at the same witnesses, at the line [nm_lineA z]. A non-NULL msg is a C string in
   the image ([msg_strA]: its bytes and NUL, the slack up to the next 8-byte boundary that the interceptor's word reads
   cover, no inner NUL, its shadow and window); every zlib message is such a literal. It does not allocate, so it takes
   no aresv_ok. Statement only.
   r1 (       ,       , found by the walk A_notemsgWA and the proof):
   - s->msg's cell lies below the run's floor or at or above the call's sp, and below 2^47. r0 let the cell sit inside
     note_msg's own 32-byte frame, where the prologue's stores overwrite it before the load (the machine then reads a
     saved register, not msg), and let its shadow byte sit anywhere;
   - msg_strA's string is not empty. The report site (A_rsiteSo) takes the bytes' shadow over the string without its
     NUL, `shz P (zlength p)`; for "" at an 8-aligned P whose granule's shadow is 1 (a 1-byte global) that is false.
     zlib sets msg only to non-empty literals ("" is only z_errmsg's Z_OK and out-of-range slots).
   r2 (                  ,           (b'),          's        fit): msg_strA's string may be empty again. A_rsiteSo r2
   (      ) asks the bytes' shadow only when the report is not empty, so "" is fine; and ZdRepA.zmsg_defA admits
   ERR_MSG(Z_OK), whose text is "". *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_nsiteS A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** note_msg's entry on the s16 ASan image *)
Definition A_NOTE_MSG : Z := AddrA.f_note_msg.

(** the line note_msg prints: "  msg none\n", or dsl_report's line for "  msg", 0 and the message *)
Definition nm_lineA (z : zstrm) : list Z :=
  if zs_msg z =? MSG_NULL then DslBytes.s "  msg none"%string ++ DslZlib.nl
  else report_line (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z)).

Section NoteMsgSiteAo.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** a C string [str] at [P] in the image, possibly empty (r2): its bytes, its NUL, the slack to the next 8-byte
      boundary (the interceptor reads words), no NUL before its end, its shadow ([shz] over the bytes and the NUL) and
      its window *)
  Definition msg_strA (m : mem) (P : Z) (str : list Z) : Prop :=
    exists slack : list byte,
      rdn psegs m (wz P) (length str + S (length slack)) = Some (to_bytes str ++ Z_to_bv 8 0 :: slack)
      /\ ~ In (Z_to_bv 8 0) (to_bytes str)
      /\ (- (P + zlength str + 1)) mod 8 <= Z.of_nat (length slack)
      /\ Forall (fun b => 0 <= b < 256) str
      /\ AddrA.img_lo <= P /\ P + zlength str + 1 + Z.of_nat (length slack) <= AddrA.img_hi
      /\ shz psegs m P (zlength str + 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P (zlength str + 1).

  (** THE SITE: note_msg(V, s = pv) from inside an arm or a site an arm calls; the stream's model [z] *)
  Definition note_msg_siteAo_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (z : zstrm) (pv ma sp : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      (* the note's two fake-frame classes (A_nsiteS) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      (* the call's sp, inside MemInvAc's zero-shadow window with the note's room below *)
      ac_sp F - ARM_STACK_A + NOTE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      (* s->msg's cell: the word ma, apart from note_msg's frame (r1), its shadow byte, its footprint *)
      rw_cells psegs m (pv + 48) [C8 (wz ma)] -> (pv + 48) mod 8 = 0 -> 0 < pv ->
      (pv + 56 <= ac_lo F \/ sp <= pv + 48) -> pv + 56 <= 2^47 ->
      u8ro psegs m (shadow_of (pv + 48)) [Z_to_bv 8 0] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (pv + 48) 8 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (pv + 48)) 1 ->
      (* the model's msg: NULL, or a C string in the image *)
      (zs_msg z = MSG_NULL -> ma = 0) ->
      (zs_msg z <> MSG_NULL -> 0 < ma /\ msg_strA m ma (ZApiMisc.zmsg (zs_msg z))) ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'   (*          the note site's post (A_nsiteSo) is on fpk *)
           /\ note_postAo librep hp AI glob_shzA F d c (nm_lineA z) LA LBL errv m sp
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_NOTE_MSG) fc None m (seg_rom psegs)).
End NoteMsgSiteAo.
