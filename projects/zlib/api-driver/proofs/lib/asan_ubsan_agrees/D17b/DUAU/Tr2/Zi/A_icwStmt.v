(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* over D17b/Both/DUA/Zi/A_icwStmt.v                                  (the mover's copy that stood in the cut tdc);       's edition s1-e2 = s1-e1                                  + this line only *)
(* BOTH-image text Both/DUA/Zi/A_icwStmt.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals, return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): inflateCopy on the set-16 dsl ASan image, LAYER 1 (the twin of
   DU/Zi/ZiCopyWalkU.copy_walkU): the whole call in BYTES, representation-free. One
   [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InflateApi2.inflateCopy_m hk st) d], post A_copyCS.copy_postA at a
   bytes view [icopy_bytesA] of the copy:
   - PRE:        's copy_call_stmtA premises (heap, D-state, stack, footprint, the destination's 112 bytes), with the
     source as the cells inflateCopy reads (the z_stream; the state's 7176 bytes, a grant of LBL; the window's
     1 << wbits bytes, a grant of LBL, when there is one);
   - POST, Z_OK: the copy's state grant NS holds the source's bytes with strm := pd, window := the new grant W', lencode /
     distcode := A_icStmt.rebaseA S NS of the source's (patch 02's two tests) and next moved by NS - S; W' holds the
     source window's bytes; pd holds the source z_stream's bytes with state := NS; the model's copy is the source with
     its two block ids replaced. Otherwise nothing is granted net.
   Layer 2 (srep_infA,        's ICOPY) follows from it.
   ZLIB 1.4 (            ,           , after s1's DU/Zi/ZiCopyWalkU): is_cellsA has the 1.4 layout and the whave cell;
   the new window holds the source window's first whave bytes (the window memcpy copies whave bytes, not 1 << wbits). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_icwStmt () := KReplay.lz_vm "##>VI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C!sF15Logic3iffC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsC!uJ;3appI!u-_5Cells4cell!xQ/!vY82K!t8k1C!z-@7Z_to_bv!t^B1!t^l!uPm5!u&<3nat!{i/!sE71!xW23Nat;of_num_uint!sd26!{e%4uint01!sC27Decimal!sD%9!sD@2!sD@:!sD@1I!|_8and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!wZe:!}D$_size!vx,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#4r$!#6$=Z!#5[H1!t|??eq_proper_proxy!vF\6Common;Startup_kit<!#4p&_app!tS?NReflexive_partial_app!vR>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,!v>/!sY>I!sY,!sc0!s\7!xd3=iff_!u}+!#9M76!yf$dK!|0<1!s]87!ul$n!|0=9add_assocC<!#9`c3Tr22Zi9A_icwStmt9is!xs%A".
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the stack inflateCopy uses below its entry sp: its frame (112) and a hook call below it. The zfree hook's free
    (AFREE_STACK,            8192) is the deepest; the zalloc hook's 4128 and __asan_memcpy's 4096-byte window fit
    below it *)
Definition ICOPY_STK_A : Z := 112 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.

(** the z_stream's 112 bytes as inflateCopy reads them: state (56), zalloc (64), zfree (72), opaque (80) *)
Definition zs_cellsA (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (wz state); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1].

(** the inflate_state's 7176 bytes as inflateCopy reads and writes them: strm (0), mode (8), wbits (68),
    whave (76), window (88), lencode (120), distcode (128), next (160); codes[] (1384 ..) lies in the last run
    (zlib 1.4: the cells of s1's DU/Zi/ZiCopyWalkU.is_cells) *)
Definition is_cellsA (strm mode : Z) (b1 : list byte) (wbits : Z) (b2 : list byte) (whave : Z) (b2' : list byte)
    (win : Z) (b3 : list byte)
    (lc dc : Z) (b4 : list byte) (nx : Z) (b5 : list byte) : list cell :=
  [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
   C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5].

(** the copy, in bytes (A_copyCS.copy_postA's srepS): its state grant NS (the block map's entry for its self id) holds
    the source state's bytes with strm := pd, window := W', the code pointers rebased; its window grant W' (when the
    model's copy has one) the source window's bytes; pd the source z_stream's bytes with state := NS *)
Definition icopy_bytesA (S W mode wbits whave lc dc nx opq : Z) (z0 z1 b1 b2 b2' b3 b4 b5 wb : list byte)
    (m : word -> option byte) (Lm : N -> option ablk3) (HA : Z -> option Z) (pd : Z) (z : zstrm) (dd : inflate_state)
    : Prop :=
  exists (blkS : ablk3) (NS W' : Z),
    Lm (is_self_blk dd) = Some blkS /\ NS = ab3_addr blkS + A_hookStmt.HOOK_HDR_A
    /\ NS + 7176 <= ab3_addr blkS + ab3_size blkS /\ (pd + 112 <= NS \/ NS + 7176 <= pd)
    /\ match is_window_blk dd with
       | Some bw => exists blkW, Lm bw = Some blkW /\ W' = ab3_addr blkW + A_hookStmt.HOOK_HDR_A
                    /\ W' + 2 ^ wbits <= ab3_addr blkW + ab3_size blkW
                    /\ (pd + 112 <= W' \/ W' + 2 ^ wbits <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)
       | None => W' = 0
       end
    /\ (W' = 0 <-> W = 0)
    /\ rw_cells psegs m NS
         (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (A_icStmt.rebaseA S NS lc) (A_icStmt.rebaseA S NS dc) b4
            (NS + (nx - S)) b5)
    /\ rw_cells psegs m pd (zs_cellsA z0 NS A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)
    (* zlib 1.4: the new window holds the source's first whave bytes; the rest is the grant's *)
    /\ (W' <> 0 -> exists wb', rw_cells psegs m W' [CB (Z.to_nat (2 ^ wbits)) wb']
                               /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).

(** what the model's copy keeps of the                    but its two block ids and, at zlib 1.4 with a window, the
    window's content (Api14.inflateCopy14_m: the source's first whave bytes over the new grant's own bytes g) *)
Definition icopy_keepA (st dd : inflate_state) : Prop :=
  exists bS ow, (ow = None <-> is_window_blk st = None)
    /\ ((ow = None /\ dd = iset_window_blk (iset_self_blk st bS) ow)
        \/ (exists wb g, ow = Some wb
              /\ dd = iset_window (iset_window_blk (iset_self_blk st bS) ow)
                        (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st)))).

(** the two cell lists, cut at every field (the flat form of s1's DU/Zi/ZiCopyWalkULem.zs_cells_split / is_cells_split):
    what the byte view (A_icViewA) opens and closes *)
Lemma zs_cellsA_flat : forall (m : word -> option byte) X z0 st za zf opq z1,
  rw_cells psegs m X (zs_cellsA z0 st za zf opq z1) <->
  rw_cells psegs m X [CB 56 z0] /\ rw_cells psegs m (X + 56) [C8 (wz st)]
  /\ rw_cells psegs m (X + 64) [C8 (wz za)] /\ rw_cells psegs m (X + 72) [C8 (wz zf)]
  /\ rw_cells psegs m (X + 80) [C8 (wz opq)] /\ rw_cells psegs m (X + 88) [CB 24 z1].
Proof.
  intros m X z0 st za zf opq z1. unfold zs_cellsA.
  change [CB 56 z0; C8 (wz st); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1]
    with ([CB 56 z0] ++ [C8 (wz st)] ++ [C8 (wz za)] ++ [C8 (wz zf)] ++ [C8 (wz opq)] ++ [CB 24 z1]).
  rewrite !Startup_kit.rw_cells_app. rewrite <- !Z.add_assoc.
  repeat match goal with
         | |- context [X + ?k] => progress (let k' := eval vm_compute in k in change k with k')
         end.
  tauto.
Qed.

Lemma is_cellsA_flat : forall (m : word -> option byte) X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
  rw_cells psegs m X (is_cellsA strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
  rw_cells psegs m X [C8 (wz strm)] /\ rw_cells psegs m (X + 8) [C4 (wz mode)]
  /\ rw_cells psegs m (X + 12) [CB 56 b1] /\ rw_cells psegs m (X + 68) [C4 (wz wbits)]
  /\ rw_cells psegs m (X + 72) [CB 4 b2] /\ rw_cells psegs m (X + 76) [C4 (wz whave)]
  /\ rw_cells psegs m (X + 80) [CB 8 b2'] /\ rw_cells psegs m (X + 88) [C8 (wz win)]
  /\ rw_cells psegs m (X + 96) [CB 24 b3] /\ rw_cells psegs m (X + 120) [C8 (wz lc)]
  /\ rw_cells psegs m (X + 128) [C8 (wz dc)] /\ rw_cells psegs m (X + 136) [CB 24 b4]
  /\ rw_cells psegs m (X + 160) [C8 (wz nx)] /\ rw_cells psegs m (X + 168) [CB 7008 b5].
Proof.
  ltac2:(KReplay.run1z (kr_t_A_icwStmt ()) [] "#+o\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1pB1000g002]S19Q!s%$g003;Q18O1S1:!s9$!s+5!s5,g003[S1;g0044S1<g005?S1=f?f>g006OS1!s-$lS1?g0086S1@Q!s1%VS1Ag009`S1BQ17f=O2S1C!tz$:FS1DQ1?O1O3S1EQ1>Q1?Q!s`':fS1FQ!s[%<O2S1GO1Q!sV-H!sV2<0S1Ig00=:S1JQ!s%~!s%lg00=Y!x2%O1S1K!s1,L!s1'!s$;S1M!sIC!s$CS1Nf;O2!vq/O!vq/Q!wD+:O2S1P!wD1Q!sQ1IQ1Kf9!st1R!st98O2S1S!st1T!st4Lf7!st1U!sI1A!st&6O2!sq1V!sq4Mf5!sq1W!sq94!sq3X!sN93!sN3Y!tA62!tA1Z!sq91!sq3[!sk+g00>8g00>Wg00?4g00?RS1\Q1\g00@0g00@N!x=1]f0!tC1^O3S1_O3S1`O3S1aO3S1bO3S1cO3S1dO3S1eO3S1fO3S1gO3S1hO3S1iO3S1jO3O4g00@lS1kQ1<Q!~K%Q1EO4S1l!s8'g00AGS1m!~e$AdS1ng00BDS1oQ1E!te%pO2S1qQ1jO4S1rO2O2g00CRS1sp-0Q1;g00DLS1t!sy&@f?!vJ9>O2S1u!vM1v!yy4C!sG1w!wa4Nf<!vD1x!ze9;O2S1y!st1z!{[6:!st1{!st99O2S1|!st1}!{[68!st1~!v%97!yM220!z@66!sq021!sq95!sq32!sN'X!sz63!sz13!sz92!sz34!sk-]f1!sk15O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3O4Q!z_+!yR$vO4S2B!s8'Q1mf?Q1nQ1oQ1v!zP$2CO2S2DQ2AO4S2EO2S2Ff0Q1kQ2B!sr-!s`$g00E=S2GQ15O1S2HO2Q1w!tA0!t/%2G!#=<'E[S2IQ!#=?$O1S2JO1S2KO2Q1x!s_>Q2IQ!#=g'2LO1S2MO2Q1z!sZ?!s]&4O1S2!~k+S2OO2Q1{!t;B!sW/PO2Q1}!t8B!t;&2!uQ&S2QO1S2R!sj'SO1S2TO2Q1~!u%E2QO!#4g+2UO2Q20!s\CJ!sW,VO2Q21!t5F!s%$!wQ'!sf,WO2Q22!sf=6!sM%XO2Q1X!sM<2L!sM%YO2Q23!sM=S!sM%ZO2Q24O4!u$AR!tv/[O2Q25O4O2!s$9S2\O2S2]Q2]g00F@p-0Q2]O2S2^O9i205lemmapB0120g00FlS2_Q!#7o'Q1jO5Q1;Q1r!u1,?Q1qQ1H!tu+?Q1m!s9$!|P%H!tg%`O2S2aQ1iO4S2bO2O2Q!#7u&Q1tQ2F!|\52D!|H$S2c!uw-!s<$!t$%w!t$%dO2S2eQ2@O4S2fO2S2gO2S2hg00HES2ip-0!s%%i211BpB1121!#9;$I@!s?%!tR$;O4S2jQ1kg00IgS2kQ2Bg00JYS2l!#9m'KL!s1+LBO3S2mQ2BO4S2nQ2EQ2gf0O;Q!v|$Q2^O9!vf%Q!va&!vF%Q1i!vb%2b!vb/2aQ1O!vb12a!u`'O!u`%oO2S2pQ1hO4S2q!vb5h!vb,2c!vh0eQ1xO4S2r!vh0e!t-'x!t-%sO2S2tQ2?O4S2uO2S2vO2S2wO2S2xQ!vh-!vc+Q!vP$Q!vK$Q2nQ2gQ2w!sPCcQ!vp'Q2mQ2cO4S2yQ2fQ2vf0O;!v`?!vD$Q1h!v`&q!v`0pQ1Q!v`2p!uX'Q!uX%zO2S2{Q1gO4S2|!v`5x!v`32r!vf0tQ1zO4S2}!vf0t!t4'z!t4%~O2S30Q2>O4S31O2S32O2S33O2S34O2S35!vkIwQ34!vkFyQ2vQ33!sPCr!w=1rO4S36Q2uQ32!w=%!w?@pQ1QQ1g!w?&|!w?0{Q1R!w?2{!v1'R!v1$37O2S38Q1fO4S39!w?435!w?92}!wE/30Q1{O4S3:!wE/30!t:'{!t:%;O2S3<Q2=O4S3=O2S3>O2S3?O2S3@O2S3AO2S3B!wJH34Q3A!wJH33Q3@!wJE36Q32Q3?!sPC}!wt1}O4S3CQ31Q3>!wt'!wv@{Q1RQ1f!wv%39!wv/38Q1T!wv138!vb'T!vb%DO2S3EQ1eO4S3F!wv5B!wv?3:!w|0<Q1!u5$G!w|0<!t@'}!t@%HO2S3IQ2<O4S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3P!x%IAQ3O!x%I@Q3N!x%I?Q3M!x%E3CQ3>Q3L!sPB3:!xS03:O4S3QQ3=Q3K!xS,!xU?!x9$Q1e!xU&F!xU0EQ1U!xU2E!w;'U!w;%RO2S3SQ1dO4S3T!xU5P!xUE3G!x[0IQ1~O4S3U!x[0I!tF'~!tF%VO2S3WQ2;O4S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_!x`IOQ3^!x`INQ3]!x`IMQ3\!x`ILQ3[!x`E3QQ3KQ3Z!sPCG!y21GO4S3`Q3JQ3Y!y2/!y4@EQ1UQ1d!y4&T!y40SQ1V!y42S!wl'V!wl%aO2S3bQ1cO4S3c!y45_!y4K3U!y:0WQ20O4S3d!y:0W!tL&20!tL%eO2S3fQ2!{|$gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3o!y?I^Q3n!y?I]Q3m!y?I\Q3l!y?I[Q3k!y?IZQ3j!y?E3`Q3YQ3i!sPCU!yi1UO4S3pQ3XQ3h!yi1!yk@SQ1VQ1c!yk&c!yk0bQ1W!yk2b!yk'W!xE%qO2S3rQ1bO4S3s!yk5o!ykQ3dQ!yq/fQ21O4S3t!yq0f!yq'!#M<$3uO2S3vQ29O4S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41!yvInQ40!yvImQ3~!yvIlQ3}!yvIkQ3|!yvIjQ3{!yvIiQ3z!yvE3pQ3hQ3y!sPCd!zH1dO4S42Q3gQ3x!zH3!zJ@bQ1WQ1b!zJ&sQ!zJ/r!#T8%!zJ-r!zJ'X!xv$43O2S44Q1aO4S45!zJ441Q!zJV3tQ!zP/vQ22O4S46!zP0v!zP'2!tX%7O2S48Q28O4S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!zUH40Q4B!zUI~Q4A!zUI}Q4@!zUI|Q4?!zUI{Q4>!zUIzQ4=!zUIyQ4<!zUE42Q3xQ4;!sPCt!{#1tO4S4DQ3wQ4:!{#5!{%@rQ1XQ1a!{%%45!yR,?Q44Q1Y!{%144!{%'Y!yO%EO2S4FQ1`O4S4G!{%5CQ!{%\46!t[,@Q48!|^$S4H!{//48Q!|T%IQ27O4S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4U!{#IBQ4T!{#H4AQ4S!{#H4@Q4R!{#H4?Q4Q!{#H4>Q4P!{#H4=Q4O!{#H4<Q4N!{#H4;Q4M!{#E4DQ4:Q4!#KkB46!{Q046O4S4VQ49Q4K!{Q7!{S?!{7$Q1`!{S&!#JX,?Q4FQ1Z!{S2F!{S'Z!{S%WO2S4XQ1_O4S4Y!{S5!{%$!{S_4HQ!{Y/IQ23O4S4Z!{Y0!#L;&2!#iL$4[O2S4\Q2!v8$]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4i!{kITQ4h!{kISQ4g!{kIRQ4f!{kIQQ4e!{kIPQ4d!{kIOQ4c!{kINQ4b!{kIMQ4a!{kILQ4`!{kE4VQ4KQ4!#Q@B4H!|=1HO4S4jQ4JQ4^!|=9!|?@FQ1ZQ1_!|?&YQ!|?/XQ1[!|?2X!|?'[!zY%kO2Q1^!#l}$!|91iQ!|9h4ZQ!|?/\!#nn2Q4\!|<'4!ta%l!#n`'S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2!|8IhQ4x!|8IgQ4w!|8IfQ4v!|8IeQ4u!|8IdQ4t!|8IcQ4s!|8IbQ4r!|8IaQ4q!|8I`Q4p!|8I_Q4o!|8E4jQ4^Q4!#T9B4Z!|b1ZO4Q4]Q4m!|_;!|a@XQ1[Q1^O5g00M2S4yQ19Q1mf>Q1mQ1pQ2`O2S4zO2S4{!sA$;Q!|92!{E&f0!#}760Q2!zw$|!#|x5Q4|Q2~O2S4}!#|]5Q4}Q3;O2S4~!#|J5Q4~Q3HO2S50!#{w5Q50Q3VO2S51!#{_5Q51Q3eO2S5!#{L6Q52Q3uO2S53!#{&5Q53Q47O2S54!#zy5Q54!#D/$55!#zp5Q55Q4[O2S56!~w456Q!~j-!s$;Q2]O2i221z!x5$2Q!wu14zQ2oO2S57O2!wr@!#|%$1mQ2CQ2d!#5e$xO4S58!x?2z!x?7~O2S59!wy759!wy%5:!wy75:!wy&;!wy8;!wy&<!wy8<!wy&=!wy8=!wy&>!wy8>!wy&?!wy8?!wy&@!wy8@!wy&A!wy5A!wyL!wt2Q1p!wC$`!wu&BO2S5C!wx9!wY0!w~$f0O2S5D!|_75D!wd&E!wd8E!wd&F!wd8F!wd&G!wd8G!wd&H!wd8H!wd&I!wd8I!wd&J!wd8J!wd&K!wd8K!wd&L!wd8L!wd&M!wd5M!wd[!|Z%5CQ2zO2S5N!|Z;!w`5!xC$C!s+$dQ2s!t1&1zO4S5O!sS-f0!$2}60!wd&P!wd8P!wd&Q!wd8Q!wd&R!wd8R!wd&S!wd8S!wd&T!wd8T!wd&U!wd8U!wd&V!wd8V!wd&W!wd5W!|Jb5B!we&X!weA!w>0Q5D!{~8D!w@&Y!w@8Y!w@&Z!w@8Z!w@&[!w@8[!w@&\!w@8\!w@&]!w@8]!w@&^!w@8^!w@&_!w@8_!w@&`!w@5`!w@\2`!s+$o!w@&aO2S5b!wCM!|0,f0O2O2S5c!wT8c!wT&d!wT8d!wT&e!wT8e!wT&f!wT8f!wT&g!wT8g!wT&h!wT8h!wT&i!wT8i!wT&j!wT8j!wT&k!wT5k!#4T`!{v%5bO2S5lQ3!tp$m!{xO!#4e31mQ2sQ2~!tJ+1{O4S5n!s[-f0!$@;60!w_&o!w_8o!w_&p!w_8p!w_&q!w_8q!w_&r!w_8r!w_&s!w_8s!w_&t!w_8t!w_&u!w_5u!#4Obb!wU&v!wUG!v~0Q5D!{a8D!w$&w!w$8w!w$&x!w$8x!w$&y!w$8y!w$&z!w$8z!w$&{!w$8{!w$&|!w$8|!w$&}!w$5}!#47a5a!w$&~!w$Vc!w$8c!w$%6!#Jr76!#Jr%6!#Jr76!#Jr%6!#Jr76!#Jr%6!#Jr76!#Jr%6!#Jr76!#Jr%6!#Jr76!#Jr%6!#Jr466!w$]o!s+$z!w$%6!s'$8!w'S!#3b2!#8E$O2S69!wD769!wD&:!wD8:!wD&;!wD8;!wD&<!wD8<!wD&=!wD8=!wD&>!wD8>!wD&?!wD8?!wD&@!wD5@!#8%f!{T%68O2S6AO2S6BQ3DO2S6C!{[U!#8:91mQ2~Q3;!tc-1}O4S6D!sc-f!{y7f!{x'E!wZ8E!wZ&F!wZ8F!wZ&G!wZ8G!wZ&H!wZ8H!wZ&I!wZ8I!wZ&J!wZ5J!#7|a6A!wE&K!wEM!vf0Q5D!#7d7D!vh&L!vh8L!vh&M!vh8M!vh&N!vh8N!vh&O!vh8O!vh&P!vh8P!vh&Q!vh5Q!#7da68!vh&R!vh\c!vh8c!vh&S!vh8S!vh&T!vh8T!vh&U!vh8U!vh&V!vh8V!vh&W!vh8W!vh&X!vh5X!#7La67!vh&Y!vh[69!#6p79!vh&Z!vh8Z!vh&[!vh8[!vh&\!vh8\!vh&]!vh8]!vh&^!vh8^!vh&_!vh5_!vh]zQ1mQ3!vh'`O2S6a!vkY!#6d8!#;B&O2S6b!w48b!w4&c!w48c!w4&d!w48d!w4&e!w48e!w4&f!w48f!w4&g!w48g!w4&h!w45h!#:~l!{2%6aO2S6iO2S6jO2S6kQ3RO2S6l!{>[!#;7?1mQ3;Q3H!t|01~O4S6m!sk-f0!wV6f0!wU&n!wU8n!wU&o!wU8o!wU&p!wU8p!wU&q!wU8q!wU&r!wU5r!#:ybj!w5&s!w5S!vN0Q5D!#KG7D!vP&t!vP8t!vP&u!vP8u!vP&v!vP8v!vP&w!vP8w!vP&x!vP5x!#:abi!vP&y!vPb!~Q85!~Q'z!vP8z!vP&{!vP8{!vP&|!vP8|!vP&}!vP8}!vP&~!vP5~!#:Iba!vP%70!vPa69!#5{79!vP%71!vP771!vP%7!$n96Q72!vP%73!vP773!vP%74!vP774!vP%75!vP475!#:1a6`!vP&6!vPbb!vP8b!vP&7!vP87!vP&8!vP88!vP&9!vP89!vP&:!vP8:!vP&;!vP5;!vP\37!s+$D!vP&<O2S7=!vS_!#96>!#=g+O2S7>!v|77>!v|&?!v|8?!v|&@!v|8@!v|&A!v|8A!v|&B!v|8B!v|&C!v|5C!#=Kr!zh%7=O2S7DO2S7EO2S7FO2S7GQ3aO2S7H!zya!#=\E1mQ3HQ3V!u=30O4S7I!ss-f0!wQ6f0!wP&!#tN77!#tN%7!#tN77!#tN%7!#tN77!#tN%7!#tN47M!#=Fa7F!v}&N!v}Y!v60Q5D!#aO7D!v8&O!v88O!v8&P!v88P!v8&Q!v88Q!v8&R!v85R!#=-a7E!v8&S!v8hc!v88c!v8&!#v477!#v4%7!#v477!#v4%7!#v477!#v4%7!#v447W!#<na7D!v8&X!v8g69!#@$79!v8&Y!v88Y!v8&Z!v88Z!v8&[!v88[!v8&!$;^47\!#<Va7=!v8&]!v8hb!v88b!v8&^!v88^!v8&_!v88_!v8&`!v88`!v8&a!v85a!#<>a7<!v8&b!v8g7>!#;R7>!v8&c!v88c!v8&d!v88d!v8&e!v88e!v8&f!v85f!v8]D!s+$R!v8&gO2S7h!v;e!#;0D!#?\-O2S7i!vl8i!vl&j!vl8j!vl&k!vl8k!vl&l!vl8l!vl&m!vl5m!#?@x!zF%7hO2S7nO2S7oO2S7pO2S7qO2S7rQ3!s-$s!z\g!#?QK1mQ3VQ3e!uV51O4S7!$c:-f0!wL6f0!wK&u!wK8u!wK&v!wK8v!wK&w!wK5w!#?;bq!vm&x!vm_!uv0Q5D!zE75D!ux&y!ux8y!ux&z!ux8z!ux&{!ux5{!#>{bp!ux&|!uxn!#5,75!#5,&}!ux8}!ux&~!ux8~!ux%80!ux480!#>cbo!ux%81!uxm69!#WM79!ux%8!%C,6Q82!ux%83!ux783!ux&4!ux54!#>Kbn!ux&5!uxnb!ux8b!ux&6!ux86!ux&7!ux87!ux&8!ux58!#>3bh!ux&9!uxm7!$H'77!$H'%8:!ux8:!ux&;!ux8;!ux&<!ux5<!#=sa7g!ux&=!uxni!ux8i!ux&!$#f78!$#f%8!$#f78!$#f%8!$#f48!$#f[Q3R!s+$a!ux&AO2S8B!u{k!#<RJ!#@y0O2S8C!v\78C!v\&D!v\8D!v\&E!v\8E!v\&F!v\5F!#@]~!y|%8BO2S8GO2S8HO2S8IO2S8JO2S8KO2S8L!u1&M!z?m!#@nQ1mQ3eQ3u!uo72O4S8N!t'-f0!wG6f0!u;&O!wF8O!wF&P!wF5P!#@Xa8!#Z7%8Q!v]e!u^0Q5!z$85!z$'R!u`8R!u`&S!u`5S!#@@a8J!tH&T!u`tc!u`8c!t>&U!u`8U!u`&V!u`5V!#@$a8I!tH&W!u`s6!#i;76!#i;%8X!u`8X!u`&Y!u`5Y!#?ha8!$4P%8Z!u`tb!u`8b!t>&!#Yo78!#Yo%8!#Yo48\!#?Pa8G!tH&]!u`s7!#<>77!#<>&!$,478!$,4%8!$,448_!#?8a8B!tH&`!u`t!$Pc77!$Pc%8a!u`8a!u`&b!u`5b!#>xa8!#n]%8c!u`s8C!#=|7C!t>&d!u`8d!u`&e!u`5e!u`]a!s+$q!tH&fO2S8g!ucq!#=DP!#Af2O2S8h!vL8h!u&&i!vL8i!vL&j!vL5j!#AJ~!#AJ$!yZ%8gO2S8kO2S8lO2S8mO2S8nO2S8oO2S8pO2S8qQ4EO2S8r!yzs!#A[W1mQ3!$,}$!v061XO4S8!%AF,@f0!wB6f0!wA&t!wA5t!#AEbp!vM&u!vMk!uF0Q5D!yc75D!uH&v!uH5v!#A,bo!uH&w!uHzc!uH8c!uH&!$2n48x!#@mbn!uH&y!uHy69!uH769!uH&z!uH5z!#@Ubm!uH&{!uHzb!uH8b!uH&|!uH5|!#@=bl!uH&}!uHy7>!uH77>!uH&!$6R48~!#?}bk!uH%90!uHz!#9]77!#9]%91!uH491!#?ebg!uH&2!uHy8C!#<#7C!uH&3!uH53!#?Ma8f!uH&4!uHzh!uH8h!uH&!$:649!$:6\3qQ1mQ43!uH&6O2S97!uKw!#=^V!#A{4O2S98!v<798!v<&9!v<59!#A_~!#A_-!y8%97O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AQ4WO2S9B!y]y!#Ap]1mQ47Q43!vI;3O4S9C!t;-f!#o`3f0!#AZa9@!v=&D!v=q!u-0Q5D!yF45D!#ABa9?!u0&E!u0~Q5c!u05c!#A&a9>!u0&F!u0~Q6!}Z569!#@ja9=!u0&G!u0~Q6!#TM46b!#@Ra9<!u0&H!u0~Q7>!u047>!#@:a9;!u0&I!u0~Q7i!u05i!#?za9:!u0&J!u0~Q8!$I$48C!#?ba97!u0&K!u0~Q8!$aW48h!#?Ja96!u0&L!u0~Q9!#|m49!#|m\43!s+$E!u0&MO2S9N!u3}!#=H\!#A`6O2S9O!v+5O!#AD~!#AD4!xn%9NO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9!w-$XQ4kO2S9Y!y@~!#AUd!#G^%[!vb=4O4S9!%dN'f0!#AC]W!v1&[!v1w!tr,Q5D!#A-]V!ts&\!ts~!ts$c!#@q]U!ts&]!ts~=!#@t%!#@\[T!ts&^!ts~!ts$b!#@G]S!ts&_!ts~=!#@J%!#@2[R!ts&`!ts~!ts$i!#?u]Q!ts&a!ts~!#?x&!#?`[P!ts&b!ts~!ts$h!#?K]N!ts&c!ts~!#?N&!#?6Z9M!ts&d!ts~!ts$O!tsXE!s+$!#9h$!tp~!#<sf!#A-8!#@mNg00MNS9eQ1kQ1lQ!#>_'?!#A$$!&h2$H!#\^-!s@'KO2!&\E%!s@3MO2!&X}%!s@3OO2!&T~%!s@3PO2!&PH%!s@3TO2!&K3%!s@3UO2!&E?%!s@3VO2!&>l%!s@3WO!$Hm2!s@'XO2!&/y%!s@3YO2!&#f%!s@3ZO2!%vg2f>Q2[O!%vY+!s$9S9fQ2]!'%A$S9gQ9gQ9fg00MiS9hQ2BQ2\Q2]!z1&!t'%AQ1mf@!wX&!&r-'!&t109i!tt/!sX'K!sX,IQ1Nf=O!&oY,!sW7M!xc4!s@'O!sq0K!&}I0!sW7!xF$Q!s@7T!sq0L!&}F0!sW7U!sW,AQ!&}J19j!sX7V!t10M!&}[19k!sZ7!y7$V!s@7XO!$|[2!s@'Y!t624!uAC!yN$!&6}+!s='[!sn0]!&}M0!ye=Q9h!so&BQ1mfA!y:3BQ17f?O2S9l!vS1mO4S9n!tm,!se'!yG3>!uF;!sW'!yG$w!s@7!yG3<!sqC!yG$z!s@7!yG3:!sqC!yG1!&{609o!sX7!yG3!&{G09p!sZ7WO!&s62!s@'XO!ya3!s@'!yG$W!s@7!y0$X!y0+!s='!y03!&{A/!y0;S9!&i;,BfA!v'-!y%$@O2S9r!v51s!tc%9nQ9!&lt$!y6/CQ1mfB!y65?!wP;!sW'MO2Q!#4J0!s@'!y63=!sqC!y6$H!s@7!y63;!sqC!y61!'2q09t!sX7!y63!'3&09u!sZ7WO2Q!#4M0!s@'X!yP4!s@'YO!%Y/2!s@'Z!#43'!s=0!y634!y6G!#3>+DQ1mfC!xG5@!sm1S9v!t`,!sZ'!xJ$m!tz/!s@'!xJ3!#3M;!sW'!xJ$w!s@7!xJ3<!sqC!xJ1!'/`09!t18!xJ3!'/q09x!sZ7!xJ$o!s@7X!xd4!s@'YO2Q!#9q0!s@'!~Z$!&^w+!s='!xJ35!xJES9y!t,-fC!~X3BO2S9z!v31{!ta7!#9?5AO2S9!#6K1!%]V%9vQ9y!yr'!yA-EQ1mfD!#8u%!st'!#4$2!%I|/!sX'!yY3!#3p;!sW'P!#3p3!s@'!yY3=!sqC!yY1!'C60:0!sX7!yY3!'?w0:1!sZ7!yY$t!s@7X!ys4!s@'!yY$p!s@7Z!#3Y'!s=0!yY36!yYE!~{,FQ1mfE!~G&}O4S:2!tG,!sC'!wo3@!v|;!sW'P!#3=3!s@'!wo3>!sqC!wo$E!s@7!wW3!';s0:!st8!wW$w!s@7X!wq4!s@'!wW$u!s@7Z!~f+!s=0!wW37!wWCS:!t'/fE!~03D!':D1:5!t\7!~,6CO2S:6!sb17!sb7!#8j2B!w]5:2Q:!u2+Q!y=/GQ1mfF!y=5A!xJ;!sW'!y=$~!s@7!y=3?!sqC!y=$v!s@7!y=3!~y0S:8!sZ7WO2Q!~d1!s@'X!yW4!s@'!y=$x!s@7Z!~J+!s=0!y=38!y=C!}l,HQ1mfG!w85!w}2S:!&}V,!sZ'P!~H&!s@5!w;3!~E<!sW'!#6C/!#KF1::!sX7!wS3!~]0S:;!sZ7WO!~`3!s@'X!wm4!s@'YO2Q!#790!s@'Z!~F+!s=0!wS39!wSAS:<!t%-fG!}h3F!}h3=!tZ7!}h6EO2S:>!sb1?!sb7!}h3D!wsCMO2Q!~[':9Q:<!yo-!y>/IQ1mfH!#C6%!tk'!#?60!t,/!sU'!yS3!~[<!sW'UO2Q!#KX&!s@1!y;3!~[0S:@!sZ7!y;$v!s@7X!yU4!s@'!y;$!tj8Z!~D+!s=0!y;3:!y;A!}f,JQ1mfI!vr%:7O4S:A!tC,!sC'!v`3B!v`;!sW'!}51!#C<0:B!sX7!vx3!~@0S:C!sZ7WO2Q!~'1!s@'X!w:4!s@'!vx$8!s@7Z!}i+!s=0!vx3;!vx?S:D!t#-fI!}33H!}33E!tX7!}36GO2S:F!sb1G!sb7!}33F!wqC!}3$?!s@7!#7i2!}~6:AQ:D!yo0!yU/KQ1mfJ!yU5C!tb;!sW'!}7${!s@7!y=3!~&0S:H!sZ7W!~,4!s@'X!yW4!s@'!y=$;!s@7ZO!}k'!s=0!y=3<!y=?!}5,LQ1mfK!vA5!w22S:I!tX,!sZ'!|s0!#B&2J!u2/!sX'!v\3!}~0S:K!sZ7!|s$B!s@7X!vv4!s@'!v\$@!s@7!v\$v!v\+!s='!v\3=!v\=S:L!s}-fK!|q3J!|q3M!tV7!|q6IO2S:N!sb1O!sb7!|q3H!{5;!sW'!|q$G!s@7!|q3F!sqCP!}d-:IQ:L!yo2!y>/MQ1mfL!y>%!#Hf0!s@'!x~3!}O0S:P!sZ7W!}R4!s@'X!y@4!s@'!x~$C!s@7Z!}8+!s=0!x~3>!x~=!|Z,NQ1mfM!{~3!#@@1QO4S:R!tW,!s['!v%3!}70S:S!u3/!sZ'!|%$J!s@7X!vC4!s@'!v%$H!s@7Z!|]+!s=0!v%3?!v%;S:!':l,NfM!|#3L!|#3U!tT7!|#6KO2S:V!sb1W!sb7!|#3J!{4;!sW'!|#$O!s@7!|#3H!sqCP!|r4!s@'!#6Y2!|r6:RQ:T!|X1O2Q!y=/OQ1mfN!y=5E!y=1!#x0/!sZ'W!}64!s@'X!yW4!s@'!y=$K!s@7Z!|t+!s=0!y=3@!y=;!|>,PQ1mfO!uJ5!v?0S:YO4S:!&oz,!s]'!uM$!#va/!s@'X!ug4!s@'!uM$P!s@7Z!|@+!s=0!uM3A!uM9S:[!sy-fO!{b3N!{b3\!tR7!{b6MO2S:]!sb1^!sb7!{b3L!zo;!sW'!{b$W!s@7!{b3J!sqCP!|U4!s@'!{b3H!sqC!#6:0!#EG1_!sX%:ZQ:!$Au5Q!y;/QQ1mfP!y;&!#Pp/!s@'X!yU4!s@'!y;$S!s@7Z!|>+!s=0!y;3B!y;9!{`,RQ1mfQ!tl&_O4S:`!t;,!sC'X!u14!s@'!to$X!s@7Z!{`+!s=0!to3C!to7S:a!sw-fQ!{&3P!{&1!tM7!{#6OO2S:b!x61c!sb7!{#3N!yA;!sW'!{#$^!s@7!{#3L!sqCP!{r4!s@'!{#3J!sqC!{#1!#CU1d!sX7!#5U2!|20S:e!{[&`Q:a!{[5O2Q!yR/SQ1mfR!yR&_!t</!s@'!yR$Y!s@7Z!{w+!s=0!yR3D!yR7!{A,TQ1mfS!tP&EO4S:f!t9,!sC'Y!ui2G!vt;!sW'Z!{r+!s=0!tj3E!tj5S:g!su-fS!{<3R!{<=!t4'!{<6QO2S:h!xK1i!sb7!{<3P!u`C!{<$c!s@7!{<3N!sqCP!|/4!s@'!{<3L!sqC!{<1!#Bj1j!sX7!{<3J!t1CWO2Q!|/':fQ:g!{S7O2Q!yf/UQ1mfT!{;&e!s|/!s@'Z!{o+!s=0!yO3F!yO5!{9,VQ1mfU!zt5I!s[1S:k!tN,!sZ'Z!{m&!s=2!tN3!{g2O2S:!$?;,VfU!zu3T!zu=!t2'!zu6S!#?m2m!s_7!zr3R!x%;!sW'!zr$i!s@7!zr3P!sqCP!{e4!s@'!zr3N!sqC!zr1!#Az1n!sX7!zr3L!t1C!zr$j!s@7XO2Q!#UP&:kQ:l!{49O2Q!yL/WQ1mfV!yL&d!yL+!s='!yL3!#B+1!zr/XQ1mfW!sp&MO4S:o!s@2!ss3!{44p!tf,XfW!z?3V!z?=!t0'!z?6U!z?3q!s_7!z?3T!wN;!sW'!z?$m!s@7!z?3R!sqCP!{24!s@'!z?3P!sqC!z?1!#A:1r!sX7!z?3N!t1C!z?$n!s@7!z?$U!s@7!#4u2K!t35:oQ:p!zp;O2Q!yc+YQ1mfX!yc5!#8<29e!sW&ZfY!y`3X!y`=ZQ1mfY!y`8W!s\3S:s!s_5!y`3V!tf1S:t!sZ5!yc$qO4S:u!sC5!yf3!zY2S:v!sZ5P!z\&S:w!sC5!yl3!z_2S:x!sZ5!yo1h!u~3y!sX5!yo3!zz2S:z!sZ5!yr$rO4S:{!sC5!yu$\O4S:|!sC5!yx3M!t<3}!sZ5Z!zn&S:~!s@2!yr3!zn2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;7O2S;8O2S;9O2S;:O2S;;O2fIQ9eQ:sQ;;fG!s1$tQ;:fE!s1$uQ;9fC!s1$vQ;8fA!s1$wQ;7f?!s1$xQ;6f=!s1$yQ;5f;!s1$zQ;4f9!s1${Q;3f7!s1$|Q;2f5!s1$}Q;1f3!s1$~Q;0f1f0O4!s$;i233H13pB0123i243H11!s3$4f0O5i253H1!$W9$5i263H10!s3$6f0O5!sN%i272H!'BP$7!s<+6i282H8!s2$8!s<+7i292H7!s2$9!s<+8i2:2H6!s2$:!s<+9i2;2H!s2%;!s<+:i2<2H4!s2$<!s<+;i2=2H!u;%=!s<+<i2>2H!u3%>!s<+=i2?2H!uZ%?!s<+>i2@1H!s1$@!s;+?i2A2H!ug%A!s<+@S;<Q;<O4Q9dg00NFS;=!$w2$Q4kO3O6Q9cQ;=Q43!$_8%!s9$bQ;=!$sx$!s9+a!s9$a!$cH%!s9$`!s9$R!$eP%!s9$_!s9$D!$gX%!s9$^!s9$7!$i`%!s9$]Q;=Q2z!$kh%!s9$\!s9$o!$mp%!s9$[!s9$`!$ox%!s9$YQ;=Q1p!$r$%3O6Q1mQ1mf>Q9XO2Q4kO2Q;=!s5$!sZ+L!uU&!$yw$!s9$K!uU'6!s9+J!uU'7!s9+I!uU':!s9+H!uU';!s9+G!uU'<!s9+F!uU'=!s9+E!uU'>!s9+D!uU'?!s9+B!uU'@!s9'!uU+AO2Q4W!uU+A!sZ+4!uB&!%>|$!s9$2!uB&!%AY$!s9$0!uB&!%D6$3O6Q8}!uB&!%Fk$!s9${!uB&!%IH$!s9$y!uB&!%K}$!s9$w!uB&!%NZ$!s9$u!uB&!%Q7$!s9$r!uB&!%Sl$!uB/8qO2Q4E!uB'!%W\$!sZ$c!u/&!%\1$!s9$!yz'!%^~$!s9$]!u/'B!s9+Z!u/'G!s9+W!u/'H!s9+T!u/'I!s9+Q!u/'J!s9+M!u/'K!s9'!u/+LO!&&^$!u/&L!sZ+=!tt&!%xn$!s9$9!tt&!%{{$!s9$5!tt&!&#0$!s9$1!tt&!&&=$3O6Q7|!tt&!&,J$!s9$x!tt&!&0W$!s9$s!tt&!&3d$!tt/7rO2Q3q!tt'!&7t$!sZ$!~4%D!&<S%!s9$]!ta'<!s9+X!ta'=!s9+S!ta'D!s9+N!ta'E!s9+H!ta'F!s9'!ta+GO2Q3a!ta+G!sZ+6!tN&!&V`$!s9$0!tN&!&ZE$3O6Q6!zC%o!&^&%!s9$s!tN&!&ag$!s9$l!tN&!&eL$!tN/6kO2Q3R!tN'!&i|$!sZ$Y!t;&!&ne$!s9$R!t;'!s9,K!t;'8!s9+C!t;'A!s9'!t;+BO2Q3D!t;+B!sG'5~!t$&!'+2$!s9$v!t$&!'0G$!s9$m!t$&!'4\$!t$/5lO2Q37!t$'!'9T$!sZ$!wz%`!t'%!s9%N!sm'B!s9'!sm+CO2Q2z!sm+C!sZ+7!sZ&!'Lt$!sZ&4{Q2o!sS'!'R,$3O6Q2a!s8%!'W6$3O6!#GG=1;!#@S%!+j9$Nif=f<f;f:f9f8f7f6f5f4f3f2f1f0O>O4Q9fO2ei2B2b!#:e$Bi2C2nx!s2$Ci2D2b!#<D$Di2E2dc!s2$Ei2F2l!s2%Fi2G2b!#<R$Gi2H3win!s3$Hi2I3b2'!s3$Ii2J5whave!s5$Ji2K2b!#<q$Ki2L5wbits!s5$Li2M2b!#<v$Mi2N4mod!s[%Ni2O4strm!s4$Oi2P1X!s1$Pi2Q1!s<%Qo").
Qed.

Section CopyWalkA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition copy_walkA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : word -> option byte)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv pd S W : Z) (z : zstrm) (st : inflate_state)
           (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte) (opq mode wbits whave lc dc nx : Z),
      (* the heap,          's statics, the D-state the hooks read and bump (copy_call_stmtA's, two ticks) *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + ICOPY_STK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) ICOPY_STK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's traces: the hook's malloc, malloc's own, free's at inflateCopy's zfree call *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the source z_stream: its state S, dsl.c's hooks; inside a client block of LB *)
      rw_cells psegs m pv (zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1) ->
      0 < pv -> pv mod 8 = 0 -> shz0 psegs m pv 112 -> amem_rng pv 112 -> AddrAU.img_hi <= pv ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> 0 <= opq < 2 ^ 64 ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      (* the source state: the payload of a 7176-byte grant of LBL *)
      rw_cells psegs m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) -> shz0 psegs m S 7176 ->
      (exists p A n, In (p, A, n) LBL /\ S = A + A_hookStmt.HOOK_HDR_A /\ S + 7176 <= A + n) ->
      16180 <= mode <= 16211 -> 0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 ->
      (* 17b, FORM A (      's edition s1-e1 of the moved text         ; this ONE premise, nothing else): lencode in
         the source's codes[] exactly when distcode is *)
      ((S + 1384 <=? lc) && (lc <=? S + 7156)) = ((S + 1384 <=? dc) && (dc <=? S + 7156)) ->
      S + 1384 <= nx <= S + 1384 + 5776 ->
      (* the source window, when the state has one: the payload of a 1 << wbits grant of LBL *)
      0 <= W < 2 ^ 64 ->
      (W <> 0 -> 0 <= wbits <= 23 /\ rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) wb] /\ shz psegs m W (2 ^ wbits)
                 /\ (W + 2 ^ wbits <= S \/ S + 7176 <= W)
                 /\ 0 <= whave <= 2 ^ wbits
                 /\ exists p A n, In (p, A, n) LBL /\ W = A + A_hookStmt.HOOK_HDR_A /\ W + 2 ^ wbits <= A + n) ->
      (* the destination: any 112 bytes of a client block of LB, apart from the stack, the source stream and state *)
      rw_cells psegs m pd [CB 112 pdj] -> pd mod 8 = 0 -> 0 < pd -> shz0 psegs m pd 112 ->
      amem_rng pd 112 -> AddrAU.img_hi <= pd -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
      (exists b, In b LB /\ ab3_addr b <= pd /\ pd + 112 <= ab3_addr b + ab3_size b) ->
      (pd + 112 <= pv \/ pv + 112 <= pd) ->
      (* the footprint: the stack to the run's top, the image, the two z_streams, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      rng RNG pd 112 -> rng RNG (shadow_of pd) (Z.of_nat (nshz pd 112)) ->
      rng RNG pv 112 -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
      (* the model state the bytes stand for (the fields inflateCopy reads) *)
      Inflate.inflateStateCheck st = false -> is_wbits st = wbits -> is_whave st = whave ->
      (W = 0 <-> is_window_blk st = None) ->
      (* zlib 1.4 (                 , board       ): the row is Api14.inflateCopy14_m (1.3.1: InflateApi2.inflateCopy_m) *)
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) d) s
        (A_copyCS.copy_postA AI (icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb) LibRepA.inf_blksA
           icopy_keepA 2 ICOPY_STK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pd) (wz pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_icStmt.A_IC) fc None m (seg_rom psegs)).
End CopyWalkA.
